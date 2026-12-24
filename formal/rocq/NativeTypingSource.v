(* Source admission for the typing/context fragment. Recognition is exact
   syntax equality, not a C++ parser or a proof of compiler/STL execution.
   The executable interpretations are the existing bounded typing and context
   evaluators. Raw source capture is independent of these reviewed regions.

   The guards over the arguments (RFC 0069) have no interpretation here. They
   stand in `Context::define` and in `check` as one block each, and the capture
   takes the lines around the block. The block is captured apart, to see that it
   is one statement and that nothing else is left out (`one_block`). It is run
   by the interpreter of the whole text, in NativeKernelGuardEntry and
   NativeKernelGuardDefineEntry. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import Syntax Typing EvidenceReplay Linear NativeBudget
  NativeBoxSource NativeTypingExecution NativeRawSubstitution NativeContextAdmission
  NativeBoundedContext Normalize NativeNormalizerExecution NativePrimitiveExecution.
Import ListNotations.
Local Open Scope string_scope.
Definition typing_source_lines : list string := [
  "std::unexpected<CoreError> fail(CoreErrorKind kind, std::string detail) {";
  "    return std::unexpected(CoreError{kind, std::move(detail)});";
  "}";
  "";
  "[[nodiscard]] std::expected<void, CoreError> validate_type(const Type& type) {";
  "    if (!is_supported(type)) {";
  "        return fail(CoreErrorKind::MalformedType, ""unsupported or malformed core type"");";
  "    }";
  "    return {};";
  "}";
  "";
  "[[nodiscard]] std::expected<Type, CoreError> type_of_impl(const Context& context, std::span<const Type> locals,";
  "                                                          const Term& term, const CoreLimits& limits,";
  "                                                          std::uint32_t depth) {";
  "    if (depth > limits.max_term_depth) {";
  "        return fail(CoreErrorKind::DepthLimitExceeded, ""term nests deeper than the core allows"");";
  "    }";
  "";
  "    return std::visit(";
  "        [&](const auto& node) -> std::expected<Type, CoreError> {";
  "            using Node = std::decay_t<decltype(node)>;";
  "";
  "            if constexpr (std::is_same_v<Node, Var>) {";
  "                if (node.index.value >= locals.size()) {";
  "                    return fail(CoreErrorKind::VariableOutOfScope,";
  "                                ""variable #"" + std::to_string(node.index.value) + "" has no enclosing binder"");";
  "                }";
  "                const Type& type = locals[locals.size() - 1 - node.index.value];";
  "                if (auto valid = validate_type(type); !valid) {";
  "                    return std::unexpected(valid.error());";
  "                }";
  "                return type;";
  "";
  "            } else if constexpr (std::is_same_v<Node, Literal>) {";
  "                Type type{node.type};";
  "                if (auto valid = validate_type(type); !valid) {";
  "                    return std::unexpected(valid.error());";
  "                }";
  "                if (!is_representable(node.type, node.value)) {";
  "                    return fail(CoreErrorKind::MalformedLiteral,";
  "                                ""literal "" + describe(node.value) + "" is not representable in "" + describe(node.type));";
  "                }";
  "                return type;";
  "";
  "            } else if constexpr (std::is_same_v<Node, Call>) {";
  "                const Definition* definition = context.lookup(node.callee);";
  "                if (definition == nullptr) {";
  "                    return fail(CoreErrorKind::UnknownDefinition,";
  "                                ""def#"" + std::to_string(node.callee.value) + "" is not defined"");";
  "                }";
  "                if (definition->parameters.size() != node.arguments.size()) {";
  "                    return fail(CoreErrorKind::ArityMismatch, ""def#"" + std::to_string(node.callee.value) + "" expects "" +";
  "                                                                  std::to_string(definition->parameters.size()) +";
  "                                                                  "" arguments but received "" +";
  "                                                                  std::to_string(node.arguments.size()));";
  "                }";
  "                for (std::size_t index = 0; index < node.arguments.size(); ++index) {";
  "                    auto argument = type_of_impl(context, locals, node.arguments[index], limits, depth + 1);";
  "                    if (!argument) {";
  "                        return argument;";
  "                    }";
  "                    if (!(*argument == definition->parameters[index])) {";
  "                        return fail(CoreErrorKind::TypeMismatch,";
  "                                    ""argument "" + std::to_string(index) + "" of def#"" +";
  "                                        std::to_string(node.callee.value) + "" has type "" + describe(*argument) +";
  "                                        "" but "" + describe(definition->parameters[index]) + "" is required"");";
  "                    }";
  "                }";
  "                return definition->result;";
  "";
  "            } else if constexpr (std::is_same_v<Node, Projection>) {";
  "                if (!is_supported(node.domain) || !node.domain.is_value())";
  "                    return fail(CoreErrorKind::MalformedType, ""projection requires a valid abstract domain"");";
  "                const auto& signature = std::get<ValueType>(node.domain.node);";
  "                if (node.index >= signature.projections.size())";
  "                    return fail(CoreErrorKind::MalformedPrimitive, ""projection index is outside its signature"");";
  "                if (node.arguments.size() != 1)";
  "                    return fail(CoreErrorKind::ArityMismatch, ""projection requires exactly one subject"");";
  "                auto subject = type_of_impl(context, locals, node.arguments[0], limits, depth + 1);";
  "                if (!subject)";
  "                    return subject;";
  "                if (*subject != node.domain)";
  "                    return fail(CoreErrorKind::TypeMismatch, ""projection subject does not match its domain signature"");";
  "                return signature.projections[node.index];";
  "";
  "            } else if constexpr (std::is_same_v<Node, Element>) {";
  "                // A fixed array admits an integer index. A proof-only lookup";
  "                // admits precisely the key type in its nominal signature.";
  "                // Both observations are total in the core; source bounds and";
  "                // map membership are independent verification obligations.";
  "                if (!is_supported(node.domain))";
  "                    return fail(CoreErrorKind::MalformedType, ""element requires a supported domain"");";
  "                const auto* lookup = std::get_if<ValueType>(&node.domain.node);";
  "                if (lookup != nullptr && (lookup->identity != ""cppl:math:lookup"" || lookup->projections.size() != 2))";
  "                    lookup = nullptr;";
  "                if (!node.domain.is_indexed() && lookup == nullptr)";
  "                    return fail(CoreErrorKind::MalformedType, ""element requires an indexed or keyed domain"");";
  "                if (node.arguments.size() != 2)";
  "                    return fail(CoreErrorKind::ArityMismatch, ""element requires exactly one subject and one index"");";
  "                auto subject = type_of_impl(context, locals, node.arguments[0], limits, depth + 1);";
  "                if (!subject)";
  "                    return subject;";
  "                if (*subject != node.domain)";
  "                    return fail(CoreErrorKind::TypeMismatch, ""element subject does not match its indexed domain"");";
  "                auto index = type_of_impl(context, locals, node.arguments[1], limits, depth + 1);";
  "                if (!index)";
  "                    return index;";
  "                if (lookup != nullptr) {";
  "                    if (*index != lookup->projections[0])";
  "                        return fail(CoreErrorKind::TypeMismatch, ""lookup key disagrees with its formal signature"");";
  "                    return lookup->projections[1];";
  "                }";
  "                if (!index->is_integer())";
  "                    return fail(CoreErrorKind::TypeMismatch, ""element index must be an integer"");";
  "                return std::get<IndexedType>(node.domain.node).element[0];";
  "            } else if constexpr (std::is_same_v<Node, FloatLiteral>) {";
  "                return float_literal_type(node);";
  "            } else if constexpr (std::is_same_v<Node, FloatPrim>) {";
  "                // RFC 0030: typed apart from the integer primitives, so no";
  "                // integer rule applies to a float.";
  "                std::vector<Type> arguments;";
  "                arguments.reserve(node.arguments.size());";
  "                for (const Term& argument : node.arguments) {";
  "                    auto argument_type = type_of_impl(context, locals, argument, limits, depth + 1);";
  "                    if (!argument_type) {";
  "                        return argument_type;";
  "                    }";
  "                    arguments.push_back(std::move(*argument_type));";
  "                }";
  "                return float_primitive_type(node.op, node.type, arguments);";
  "            } else {";
  "                static_assert(std::is_same_v<Node, Prim>, ""every term former is typed by its own rule"");";
  "                const Type type{node.type};";
  "                if (auto valid = validate_type(type); !valid) {";
  "                    return std::unexpected(valid.error());";
  "                }";
  "                if (!is_arithmetic(node.op) && !is_comparison(node.op) && !is_representability(node.op) &&";
  "                    node.op != PrimOp::Not && node.op != PrimOp::Select && node.op != PrimOp::Quotient &&";
  "                    node.op != PrimOp::Remainder && node.op != PrimOp::Convert) {";
  "                    return fail(CoreErrorKind::MalformedPrimitive, ""unrecognized primitive"");";
  "                }";
  "                if (node.op == PrimOp::Not && !(node.type == kBoolean)) {";
  "                    return fail(CoreErrorKind::TypeMismatch, ""negation requires a boolean"");";
  "                }";
  "                // Every sum, difference and product of `@Z` is a value of it,";
  "                // so a representability test there would state nothing: it is";
  "                // not a primitive of `@Z` (KERNEL.md 4, 5).";
  "                if (is_representability(node.op) && is_unbounded(node.type)) {";
  "                    return fail(CoreErrorKind::TypeMismatch, describe(node.op) +";
  "                                                                 "" is stated at a machine integer type, not at "" +";
  "                                                                 describe(node.type));";
  "                }";
  "                const std::size_t required_arity = arity(node.op);";
  "                if (node.arguments.size() != required_arity) {";
  "                    return fail(CoreErrorKind::ArityMismatch,";
  "                                describe(node.op) + "" expects "" + std::to_string(required_arity) +";
  "                                    "" arguments but received "" + std::to_string(node.arguments.size()));";
  "                }";
  "                // A conversion's argument is of whatever integer type it is";
  "                // converted from; that type is the argument's own, so it is";
  "                // derived here rather than stated, and anything but a";
  "                // supported integer is refused (RFC 0019).";
  "                if (node.op == PrimOp::Convert) {";
  "                    auto argument_type = type_of_impl(context, locals, node.arguments[0], limits, depth + 1);";
  "                    if (!argument_type) {";
  "                        return argument_type;";
  "                    }";
  "                    if (!argument_type->is_integer()) {";
  "                        return fail(CoreErrorKind::TypeMismatch,";
  "                                    ""convert operates on an integer but received "" + describe(*argument_type));";
  "                    }";
  "                    return Type{node.type};";
  "                }";
  "                for (std::size_t index = 0; index < node.arguments.size(); ++index) {";
  "                    const auto& argument = node.arguments[index];";
  "                    const Type expected = node.op == PrimOp::Select && index == 0 ? Type{kBoolean} : type;";
  "                    auto argument_type = type_of_impl(context, locals, argument, limits, depth + 1);";
  "                    if (!argument_type) {";
  "                        return argument_type;";
  "                    }";
  "                    if (!(*argument_type == expected)) {";
  "                        return fail(CoreErrorKind::TypeMismatch, describe(node.op) + "" operates on "" +";
  "                                                                     describe(expected) + "" but received "" +";
  "                                                                     describe(*argument_type));";
  "                    }";
  "                }";
  "                return is_comparison(node.op) || is_representability(node.op) ? Type{kBoolean} : type;";
  "            }";
  "        },";
  "        term.node);";
  "}";
  ""
].
Definition admission_source_lines : list string := [
  "std::expected<void, CoreError> Context::define(Definition definition) {";
  "    if (lookup(definition.id) != nullptr) {";
  "        return fail(CoreErrorKind::DuplicateDefinition,";
  "                    ""def#"" + std::to_string(definition.id.value) + "" is already defined"");";
  "    }";
  "";
  "    for (const Type& parameter : definition.parameters) {";
  "        if (auto valid = validate_type(parameter); !valid) {";
  "            return valid;";
  "        }";
  "    }";
  "    if (auto valid = validate_type(definition.result); !valid) {";
  "        return valid;";
  "    }";
  "";
  "    // The body is checked against the context as it stands, which excludes the";
  "    // definition being added. A definition therefore cannot call itself or any";
  "    // later definition, and the call graph stays acyclic.";
  "    const CoreLimits limits{};";
  "    auto body_type = type_of_impl(*this, definition.parameters, definition.body, limits, 0);";
  "    if (!body_type) {";
  "        return std::unexpected(body_type.error());";
  "    }";
  "    if (!(*body_type == definition.result)) {";
  "        return fail(CoreErrorKind::TypeMismatch, ""definition '"" + definition.name + ""' returns "" +";
  "                                                     describe(*body_type) + "" but declares "" +";
  "                                                     describe(definition.result));";
  "    }";
  "";
  "    append_definition(std::move(definition));";
  "    return {};";
  "}";
  "";
  "const Definition* Context::lookup(DefId id) const noexcept {";
  "    for (const Definition& definition : definitions_) {";
  "        if (definition.id == id) {";
  "            return &definition;";
  "        }";
  "    }";
  "    return nullptr;";
  "}";
  "";
  "std::expected<Type, CoreError> type_of(const Context& context, std::span<const Type> locals, const Term& term,";
  "                                       const CoreLimits& limits) try {";
  "    if (limits.max_term_depth == std::numeric_limits<std::uint32_t>::max()) {";
  "        return fail(CoreErrorKind::DepthLimitExceeded, ""depth limit leaves no room for a checked successor"");";
  "    }";
  "    return type_of_impl(context, locals, term, limits, 0);";
  "} catch (const std::bad_variant_access&) {";
  "    // The term, or a type it or a binder it names carries, is a variant that an";
  "    // exception left valueless. Nothing has been changed, so the call refuses.";
  "    return fail(CoreErrorKind::MalformedPrimitive, ""term or local type holds a valueless variant"");";
  "}";
  ""
].
(* A block of a function's body, with the comment before it and the empty lines
   around it. Its lines lie deeper than its braces. *)
Fixpoint to_block (src : list string) : list string :=
  match src with
  | line :: rest => if String.eqb line "" || String.prefix "    //" line then to_block rest else src
  | [] => []
  end.
Definition one_block (src : list string) : bool :=
  match to_block src with
  | first :: rest =>
      String.eqb first "    {" &&
      match to_block (rev rest) with
      | last :: inner => String.eqb last "    }" && forallb (fun line => String.eqb line "" || String.prefix "        " line) inner
      | [] => false
      end
  | [] => false
  end.
Definition float_type_source_lines : list string := [
  "std::expected<Type, CoreError> float_literal_type(const FloatLiteral& literal) {";
  "    if (!is_format(literal.format)) {";
  "        return fail(CoreErrorKind::MalformedType, ""float literal of an unsupported format"");";
  "    }";
  "    // A NaN only as the one NaN, and nothing past the format's width";
  "    // (`canonicalb`): canonical encodings and values correspond one to one.";
  "    if (!floating::canonicalb(literal.format, literal.bits)) {";
  "        return fail(CoreErrorKind::MalformedLiteral, ""float literal "" + describe_float_bits(literal.bits) +";
  "                                                         "" is not a canonical "" + describe(literal.format) +";
  "                                                         "" encoding"");";
  "    }";
  "    return Type::floating(literal.format);";
  "}";
  "";
  "std::expected<Type, CoreError> float_primitive_type(FloatOp op, const Type& annotation,";
  "                                                    std::span<const Type> arguments) {";
  "    if (!is_supported(annotation)) {";
  "        return fail(CoreErrorKind::MalformedType, describe(op) + "" is annotated with an unsupported type"");";
  "    }";
  "    if (arity(op) == 0) {";
  "        return fail(CoreErrorKind::MalformedPrimitive, ""unrecognized float primitive"");";
  "    }";
  "    if (arguments.size() != arity(op)) {";
  "        return fail(CoreErrorKind::ArityMismatch, describe(op) + "" expects "" + std::to_string(arity(op)) +";
  "                                                      "" arguments but received "" + std::to_string(arguments.size()));";
  "    }";
  "    switch (op) {";
  "        // A conversion's source type is its operand's own; the annotation is";
  "        // the target.";
  "        case FloatOp::FOfInt:";
  "            if (!annotation.is_float() || !arguments[0].is_integer()) {";
  "                return fail(CoreErrorKind::TypeMismatch, ""fof_int converts an integer into a float type, not "" +";
  "                                                             describe(arguments[0]) + "" into "" + describe(annotation));";
  "            }";
  "            return annotation;";
  "        case FloatOp::FTrunc:";
  "            // A machine integer type, 1 <= w <= 64: the truncation of a float";
  "            // may be past every bound `@Z` holds.";
  "            if (!annotation.is_integer() || !is_machine(annotation.integer_type()) || !arguments[0].is_float()) {";
  "                return fail(CoreErrorKind::TypeMismatch, ""ftrunc converts a float into a machine integer type, not "" +";
  "                                                             describe(arguments[0]) + "" into "" + describe(annotation));";
  "            }";
  "            return annotation;";
  "        case FloatOp::FConvert:";
  "            if (!annotation.is_float() || !arguments[0].is_float()) {";
  "                return fail(CoreErrorKind::TypeMismatch, ""fconvert converts between float types, not "" +";
  "                                                             describe(arguments[0]) + "" into "" + describe(annotation));";
  "            }";
  "            return annotation;";
  "        default:";
  "            break;";
  "    }";
  "    // The arithmetic, the comparisons and the classification are stated at";
  "    // their operands' type.";
  "    if (!annotation.is_float()) {";
  "        return fail(CoreErrorKind::TypeMismatch,";
  "                    describe(op) + "" is stated at a float type, not "" + describe(annotation));";
  "    }";
  "    for (const Type& argument : arguments) {";
  "        if (!(argument == annotation)) {";
  "            return fail(CoreErrorKind::TypeMismatch,";
  "                        describe(op) + "" operates on "" + describe(annotation) + "" but received "" + describe(argument));";
  "        }";
  "    }";
  "    return yields_boolean(op) ? Type{kBoolean} : annotation;";
  "}";
  ""
].
Definition term_dispatch_source_lines : list string := [
  "std::string describe(PrimOp op) {";
  "    switch (op) {";
  "        case PrimOp::AddWrap:";
  "            return ""add_wrap"";";
  "        case PrimOp::Equal:";
  "            return ""eq"";";
  "        case PrimOp::NotEqual:";
  "            return ""ne"";";
  "        case PrimOp::Less:";
  "            return ""lt"";";
  "        case PrimOp::LessEqual:";
  "            return ""le"";";
  "        case PrimOp::Greater:";
  "            return ""gt"";";
  "        case PrimOp::GreaterEqual:";
  "            return ""ge"";";
  "        case PrimOp::Not:";
  "            return ""not"";";
  "        case PrimOp::Select:";
  "            return ""select"";";
  "        case PrimOp::SubWrap:";
  "            return ""sub_wrap"";";
  "        case PrimOp::MulWrap:";
  "            return ""mul_wrap"";";
  "        case PrimOp::AddFits:";
  "            return ""add_fits"";";
  "        case PrimOp::SubFits:";
  "            return ""sub_fits"";";
  "        case PrimOp::MulFits:";
  "            return ""mul_fits"";";
  "        case PrimOp::Quotient:";
  "            return ""quot"";";
  "        case PrimOp::Remainder:";
  "            return ""rem"";";
  "        case PrimOp::Convert:";
  "            return ""convert"";";
  "    }";
  "    return ""<unknown-primitive>"";";
  "}";
  "";
  "std::string describe(FloatOp op) {";
  "    switch (op) {";
  "        case FloatOp::FAdd:";
  "            return ""fadd"";";
  "        case FloatOp::FSub:";
  "            return ""fsub"";";
  "        case FloatOp::FMul:";
  "            return ""fmul"";";
  "        case FloatOp::FDiv:";
  "            return ""fdiv"";";
  "        case FloatOp::FNeg:";
  "            return ""fneg"";";
  "        case FloatOp::FEq:";
  "            return ""feq"";";
  "        case FloatOp::FLt:";
  "            return ""flt"";";
  "        case FloatOp::FLe:";
  "            return ""fle"";";
  "        case FloatOp::FUnord:";
  "            return ""funord"";";
  "        case FloatOp::IsNan:";
  "            return ""is_nan"";";
  "        case FloatOp::IsInf:";
  "            return ""is_inf"";";
  "        case FloatOp::IsFinite:";
  "            return ""is_finite"";";
  "        case FloatOp::Signbit:";
  "            return ""signbit"";";
  "        case FloatOp::FOfInt:";
  "            return ""fof_int"";";
  "        case FloatOp::FTrunc:";
  "            return ""ftrunc"";";
  "        case FloatOp::FConvert:";
  "            return ""fconvert"";";
  "    }";
  "    return ""<unknown-float-primitive>"";";
  "}";
  "";
  "std::size_t arity(FloatOp op) {";
  "    switch (op) {";
  "        case FloatOp::FAdd:";
  "        case FloatOp::FSub:";
  "        case FloatOp::FMul:";
  "        case FloatOp::FDiv:";
  "        case FloatOp::FEq:";
  "        case FloatOp::FLt:";
  "        case FloatOp::FLe:";
  "        case FloatOp::FUnord:";
  "            return 2;";
  "        case FloatOp::FNeg:";
  "        case FloatOp::IsNan:";
  "        case FloatOp::IsInf:";
  "        case FloatOp::IsFinite:";
  "        case FloatOp::Signbit:";
  "        case FloatOp::FOfInt:";
  "        case FloatOp::FTrunc:";
  "        case FloatOp::FConvert:";
  "            return 1;";
  "    }";
  "    return 0;";
  "}";
  "";
  "bool yields_boolean(FloatOp op) {";
  "    switch (op) {";
  "        case FloatOp::FEq:";
  "        case FloatOp::FLt:";
  "        case FloatOp::FLe:";
  "        case FloatOp::FUnord:";
  "        case FloatOp::IsNan:";
  "        case FloatOp::IsInf:";
  "        case FloatOp::IsFinite:";
  "        case FloatOp::Signbit:";
  "            return true;";
  "        default:";
  "            return false;";
  "    }";
  "}";
  "";
  "bool is_arithmetic(PrimOp op) {";
  "    return op == PrimOp::AddWrap || op == PrimOp::SubWrap || op == PrimOp::MulWrap;";
  "}";
  "";
  "bool is_representability(PrimOp op) {";
  "    return op == PrimOp::AddFits || op == PrimOp::SubFits || op == PrimOp::MulFits;";
  "}";
  "";
  "bool yields_boolean(PrimOp op) {";
  "    return is_comparison(op) || is_representability(op) || op == PrimOp::Not;";
  "}";
  "";
  "std::size_t arity(PrimOp op) {";
  "    switch (op) {";
  "        case PrimOp::Select:";
  "            return 3;";
  "        case PrimOp::Not:";
  "        case PrimOp::Convert:";
  "            return 1;";
  "        case PrimOp::AddWrap:";
  "        case PrimOp::SubWrap:";
  "        case PrimOp::MulWrap:";
  "        case PrimOp::Equal:";
  "        case PrimOp::NotEqual:";
  "        case PrimOp::Less:";
  "        case PrimOp::LessEqual:";
  "        case PrimOp::Greater:";
  "        case PrimOp::GreaterEqual:";
  "        case PrimOp::AddFits:";
  "        case PrimOp::SubFits:";
  "        case PrimOp::MulFits:";
  "        case PrimOp::Quotient:";
  "        case PrimOp::Remainder:";
  "            return 2;";
  "    }";
  "    return 0;";
  "}";
  "";
  "bool is_comparison(PrimOp op) {";
  "    switch (op) {";
  "        case PrimOp::Equal:";
  "        case PrimOp::NotEqual:";
  "        case PrimOp::Less:";
  "        case PrimOp::LessEqual:";
  "        case PrimOp::Greater:";
  "        case PrimOp::GreaterEqual:";
  "            return true;";
  "        default:";
  "            return false;";
  "    }";
  "}";
  ""
].

Record typing_source_bundle := TypingSourceBundle {
  source_typing : list string;
  source_admission : list string;
  source_float_type : list string;
  source_term_dispatch : list string
}.
Definition reviewed_typing_source := TypingSourceBundle typing_source_lines
  admission_source_lines float_type_source_lines term_dispatch_source_lines.
Definition recognize_typing_source (src : typing_source_bundle) : bool :=
  lines_eqb (source_typing src) typing_source_lines &&
  lines_eqb (source_admission src) admission_source_lines &&
  lines_eqb (source_float_type src) float_type_source_lines &&
  lines_eqb (source_term_dispatch src) term_dispatch_source_lines.
Theorem recognize_typing_source_exact : forall src,
  recognize_typing_source src = true <-> src = reviewed_typing_source.
Proof.
  intros [a b c d]. unfold recognize_typing_source, reviewed_typing_source.
  cbn [source_typing source_admission source_float_type source_term_dispatch].
  repeat rewrite andb_true_iff. repeat rewrite lines_eqb_exact.
  split.
  - intros [[[A B] C] D]. subst. reflexivity.
  - intros E. inversion E. auto.
Qed.
Definition source_infer src ds locals depth t :=
  if recognize_typing_source src then infer_native_raw (replay_sig ds) locals depth t else None.
Definition source_define src ds row :=
  if recognize_typing_source src then bounded_define ds row else None.
Definition source_context src pending :=
  if recognize_typing_source src then bounded_context pending else None.
Theorem source_typing_refines : forall src ds locals depth t T,
  source_infer src ds locals depth t = Some T ->
  src = reviewed_typing_source /\
  exists u, decode_term t = Some u /\ type_of (replay_sig ds) (rev locals) u = Some T.
Proof.
  intros src ds locals depth t T E. unfold source_infer in E.
  destruct (recognize_typing_source src) eqn:S; [|discriminate].
  split; [now apply (proj1 (recognize_typing_source_exact _))|].
  eapply infer_native_raw_refines; eauto.
Qed.
Theorem source_definition_refines : forall src ds row next,
  source_define src ds row = Some next ->
  src = reviewed_typing_source /\ context_define ds row = Some next.
Proof.
  intros src ds row next E. unfold source_define in E.
  destruct (recognize_typing_source src) eqn:S; [|discriminate].
  split; [now apply (proj1 (recognize_typing_source_exact _))|eapply bounded_define_refines; eauto].
Qed.
Theorem source_context_refines : forall src pending C,
  source_context src pending = Some C ->
  src = reviewed_typing_source /\
  (forall d, c_sig C d = replay_sig pending d) /\
  (forall d, c_body C d = replay_body pending d) /\
  well_founded (direct_dependency pending).
Proof.
  intros src pending C E. unfold source_context in E.
  destruct (recognize_typing_source src) eqn:S; [|discriminate].
  split; [now apply (proj1 (recognize_typing_source_exact _))|].
  destruct (bounded_context_native_tables _ _ E) as [Sig [Body [_ WF]]].
  exact (conj Sig (conj Body WF)).
Qed.

(* The same pinned unit also contains the recursive normalizer and definition substitution. *)
Definition normalization_source_lines : list string := [
  "[[nodiscard]] std::expected<Term, CoreError> substitute(const Term& term, const std::vector<Term>& arguments,";
  "                                                        const CoreLimits& limits, std::uint32_t depth) {";
  "    if (depth > limits.max_term_depth) {";
  "        return fail(CoreErrorKind::DepthLimitExceeded, ""substitution nests deeper than the core allows"");";
  "    }";
  "";
  "    return std::visit(";
  "        [&](const auto& node) -> std::expected<Term, CoreError> {";
  "            using Node = std::decay_t<decltype(node)>;";
  "";
  "            if constexpr (std::is_same_v<Node, Var>) {";
  "                if (node.index.value >= arguments.size()) {";
  "                    return fail(CoreErrorKind::VariableOutOfScope, ""definition body references variable #"" +";
  "                                                                       std::to_string(node.index.value) +";
  "                                                                       "" which is not one of its parameters"");";
  "                }";
  "                return arguments[arguments.size() - 1 - node.index.value];";
  "";
  "            } else if constexpr (std::is_same_v<Node, Literal> || std::is_same_v<Node, FloatLiteral>) {";
  "                return Term{node};";
  "";
  "            } else {";
  "                // Do not copy unvisited children outside the checked recursion.";
  "                Node replaced = detail::empty_term_node(node);";
  "                replaced.arguments.reserve(node.arguments.size());";
  "                for (const Term& argument : node.arguments) {";
  "                    auto substituted = substitute(argument, arguments, limits, depth + 1);";
  "                    if (!substituted) {";
  "                        return substituted;";
  "                    }";
  "                    replaced.arguments.push_back(std::move(*substituted));";
  "                }";
  "                return Term{std::move(replaced)};";
  "            }";
  "        },";
  "        term.node);";
  "}";
  "";
  "[[nodiscard]] std::expected<Term, CoreError> normalize_impl(const Context& context, const Term& term,";
  "                                                            const CoreLimits& limits, std::uint64_t& steps,";
  "                                                            std::uint32_t depth) {";
  "    if (depth > limits.max_term_depth) {";
  "        return fail(CoreErrorKind::DepthLimitExceeded, ""normalization nests deeper than the core allows"");";
  "    }";
  "    if (steps > limits.max_normalization_steps) {";
  "        return fail(CoreErrorKind::NormalizationBudgetExhausted, ""normalization exceeded its step budget"");";
  "    }";
  "";
  "    return std::visit(";
  "        [&](const auto& node) -> std::expected<Term, CoreError> {";
  "            using Node = std::decay_t<decltype(node)>;";
  "";
  "            if constexpr (std::is_same_v<Node, Var> || std::is_same_v<Node, Literal> ||";
  "                          std::is_same_v<Node, FloatLiteral>) {";
  "                return Term{node};";
  "";
  "            } else if constexpr (std::is_same_v<Node, Call>) {";
  "                const Definition* definition = context.lookup(node.callee);";
  "                if (definition == nullptr) {";
  "                    return fail(CoreErrorKind::UnknownDefinition,";
  "                                ""def#"" + std::to_string(node.callee.value) + "" is not defined"");";
  "                }";
  "                if (definition->parameters.size() != node.arguments.size()) {";
  "                    return fail(CoreErrorKind::ArityMismatch, ""def#"" + std::to_string(node.callee.value) +";
  "                                                                  "" applied with the wrong number of arguments"");";
  "                }";
  "";
  "                std::vector<Term> arguments;";
  "                arguments.reserve(node.arguments.size());";
  "                for (const Term& argument : node.arguments) {";
  "                    auto normalized = normalize_impl(context, argument, limits, steps, depth + 1);";
  "                    if (!normalized) {";
  "                        return normalized;";
  "                    }";
  "                    arguments.push_back(std::move(*normalized));";
  "                }";
  "";
  "                if (steps == limits.max_normalization_steps) {";
  "                    return fail(CoreErrorKind::NormalizationBudgetExhausted, ""normalization exceeded its step budget"");";
  "                }";
  "                ++steps;";
  "                auto unfolded = substitute(definition->body, arguments, limits, depth + 1);";
  "                if (!unfolded) {";
  "                    return unfolded;";
  "                }";
  "                return normalize_impl(context, *unfolded, limits, steps, depth + 1);";
  "";
  "            } else {";
  "                std::vector<Term> arguments;";
  "                arguments.reserve(node.arguments.size());";
  "                for (const Term& argument : node.arguments) {";
  "                    auto normalized = normalize_impl(context, argument, limits, steps, depth + 1);";
  "                    if (!normalized) {";
  "                        return normalized;";
  "                    }";
  "                    arguments.push_back(std::move(*normalized));";
  "                }";
  "";
  "                if (steps == limits.max_normalization_steps) {";
  "                    return fail(CoreErrorKind::NormalizationBudgetExhausted, ""normalization exceeded its step budget"");";
  "                }";
  "                ++steps;";
  "                if constexpr (std::is_same_v<Node, Projection>) {";
  "                    if (!is_supported(node.domain) || !node.domain.is_value() || arguments.size() != 1 ||";
  "                        node.index >= std::get<ValueType>(node.domain.node).projections.size())";
  "                        return fail(CoreErrorKind::MalformedPrimitive, ""malformed projection"");";
  "                    return Term{Projection{node.domain, node.index, std::move(arguments)}};";
  "                } else if constexpr (std::is_same_v<Node, Element>) {";
  "                    // Indexed and keyed observations remain uninterpreted.";
  "                    // Normalize only the subject and key, not the observation.";
  "                    const auto* lookup = std::get_if<ValueType>(&node.domain.node);";
  "                    const bool keyed =";
  "                        lookup != nullptr && lookup->identity == ""cppl:math:lookup"" && lookup->projections.size() == 2;";
  "                    if (!is_supported(node.domain) || (!node.domain.is_indexed() && !keyed) || arguments.size() != 2)";
  "                        return fail(CoreErrorKind::MalformedPrimitive, ""malformed element"");";
  "                    return Term{Element{node.domain, std::move(arguments)}};";
  "                } else if constexpr (std::is_same_v<Node, FloatPrim>) {";
  "                    return normalize_float_primitive(node.op, node.type, std::move(arguments));";
  "                } else {";
  "                    static_assert(std::is_same_v<Node, Prim>, ""every term former is normalized by its own rule"");";
  "                    return normalize_primitive(node.op, node.type, std::move(arguments), limits, steps);";
  "                }";
  "            }";
  "        },";
  "        term.node);";
  "}";
  ""
].
Definition normalization_entry_lines : list string := [
  "std::expected<Term, CoreError> normalize(const Context& context, const Term& term, const CoreLimits& limits) try {";
  "    if (limits.max_term_depth == std::numeric_limits<std::uint32_t>::max()) {";
  "        return fail(CoreErrorKind::DepthLimitExceeded, ""depth limit leaves no room for a checked successor"");";
  "    }";
  "    std::uint64_t steps = 0;";
  "    return normalize_impl(context, term, limits, steps, 0);";
  "} catch (const std::bad_variant_access&) {";
  "    return fail(CoreErrorKind::MalformedPrimitive, ""term holds a valueless variant"");";
  "}";
  ""
].
Record normalization_source_bundle := NormalizationSourceBundle {
  normalization_typing_source : typing_source_bundle;
  source_normalization : list string;
  source_normalization_entry : list string
}.
Definition reviewed_normalization_source := NormalizationSourceBundle reviewed_typing_source
  normalization_source_lines normalization_entry_lines.
Definition recognize_normalization_source src :=
  recognize_typing_source (normalization_typing_source src) &&
  lines_eqb (source_normalization src) normalization_source_lines &&
  lines_eqb (source_normalization_entry src) normalization_entry_lines.
Theorem recognize_normalization_source_exact : forall src,
  recognize_normalization_source src = true <-> src = reviewed_normalization_source.
Proof.
  intros [a b c]. unfold recognize_normalization_source, reviewed_normalization_source.
  cbn [normalization_typing_source source_normalization source_normalization_entry].
  repeat rewrite andb_true_iff. rewrite recognize_typing_source_exact.
  repeat rewrite lines_eqb_exact. split.
  - intros [[A B] C]. subst. reflexivity.
  - intros E. inversion E. auto.
Qed.
Definition source_normalize src ds depth degree limit t :=
  if recognize_normalization_source src then
    normalize_public (replay_sig ds) (replay_body ds)
      (extended_integer_leaf depth degree limit) extended_float_leaf limit depth t
  else None.
Theorem source_normalization_refines : forall src ds depth degree limit t r,
  (0 <= limit <= uint64_max)%Z -> source_normalize src ds depth degree limit t = Some r ->
  src = reviewed_normalization_source /\ r = norm (replay_sig ds) (replay_body ds) (S depth) t.
Proof.
  intros src ds depth degree limit t r L E. unfold source_normalize in E.
  destruct (recognize_normalization_source src) eqn:Recognized; [|discriminate].
  split; [now apply (proj1 (recognize_normalization_source_exact _))|].
  eapply normalize_public_refines; [exact L|apply extended_primitive_contract; exact L|exact E].
Qed.

(* The keyed branch of the Element rule: a lookup is typed by its exact nominal
   signature and key type, and only then. Refinement alone would also hold of
   a model that refused every lookup. *)
Definition typing_lookup id obs := infer_native_public typing_empty_sig [TValue id obs] 1
  (Elem (TValue id obs) (Var 0) (Lit 16 false 0%Z)).
Example native_typing_keyed_observation :
  typing_lookup "cppl:math:lookup" [typing_u16;typing_i8] = Some typing_i8.
Proof. vm_compute. reflexivity. Qed.
Example native_typing_rejects_other_keyed_domains : map (fun d => typing_lookup (fst d) (snd d))
  [("cppl:math:lookup",[typing_i8;typing_i8]); ("other",[typing_u16;typing_i8]);
   ("cppl:math:lookup",[typing_u16]); ("cppl:math:lookup",[typing_u16;typing_i8;typing_u16])] = [None;None;None;None].
Proof. vm_compute. reflexivity. Qed.
