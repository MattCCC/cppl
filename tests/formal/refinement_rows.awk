# Reads the snapshot writers (compiler/driver/src/refinement_snapshot_*.cpp) and
# states in C++, for each record: its C++ type and tag, the sort of every value
# written and the members accounted for by its projection. The few members
# outside the projection are checked by name and type.
function auxiliary(name, sort) {
    check = check "        static_assert(std::same_as<decltype(x." name "), " sort ">);\n"
    check = check "        static_assert(std::same_as<decltype(m_" name "), const " sort ">);\n"
    return ", m_" name
}
function finish(    s, n, i, c, depth, part, field, types, name, names, member, members, seen, accessors) {
    s = text
    sub(/^[^(]*\(/, "", s); sub(/\);[[:space:]]*$/, "", s)
    for (i = 1; i <= length(s); i++) {
        c = substr(s, i, 1)
        if (c == "(") depth++
        if (c == ")") depth--
        if (c == "," && depth == 0) { field[++n] = part; part = "" } else part = part c
    }
    field[++n] = part
    for (i = 1; i <= n; i++) gsub(/^[[:space:]]+|[[:space:]]+$/, "", field[i])
    if (type == "obligations::ProofUse" || type == "obligations::Program") {
        if (!(type in alternatives)) ordered[++count] = type
        alternatives[type] = alternatives[type] " " field[1]
    } else tags = tags "template <> struct Tag<" type "> { static constexpr std::string_view value = " field[1] "; };\n"
    for (i = 2; i <= n; i++) {
        types = types (i > 2 ? ", " : "") "decltype((" field[i] "))"
        name = field[i]
        gsub(/^\(\*|\)$/, "", name); sub(/^x\./, "", name)
        member = name; sub(/[.(].*$/, "", member)
        if (member "()" == name || member "(" == name) accessors = 1
        if (!(member in seen)) { seen[member] = 1; members = members (members == "" ? "" : ", ") "m_" member }
        gsub(/[()]/, "", name); sub(/\.has_value$/, "", name); gsub(/\./, "_", name)
        names = names (i > 2 ? ", " : "") "\"" name "\""
    }
    check = ""
    if (type == "obligations::ProofUse") members = members auxiliary("law", "bool")
    if (type == "vir::InductionStep") members = members auxiliary("predecessor", "std::string")
    # Guarded calls have a distinct, non-scalar tag. No ordinary BoundIndex
    # relies on callee. Version 5 cannot express typed reductions or memory
    # dependencies, which capture checks before writing the compilation.
    if (type == "source::BoundIndex") members = members auxiliary("callee", "std::string")
    # field_component maps a Clang declaration ordinal to a component
    # before capture. CProjection and VProjection carry the resolved index.
    if (type == "clangbridge::Representation")
        members = members auxiliary("omitted_fields", "std::vector<std::size_t>")
    # The writer checks that the site list determines the edge kind. The
    # physical diagnostic offset only maps tokens to the original source.
    if (type == "clangbridge::ExceptionalEdge")
        members = members auxiliary("kind", "clangbridge::ExceptionalEdge::Kind")
    if (type == "clangbridge::Diagnostic")
        members = members auxiliary("main_file_offset", "std::optional<std::size_t>")
    if (type == "obligations::Obligation") {
        members = members auxiliary("binder_causes", "std::map<std::size_t, std::string>")
        members = members auxiliary("schema", "std::string")
        sub(/m_trusted,/, "m_trusted" auxiliary("local_schema", "bool") ",", members)
        members = members auxiliary("schema_origin", "std::string")
        members = members auxiliary("written_in", "std::optional<vir::ProofId>")
    }
    if (type == "obligations::TrustedMemoryAssumption") members = members auxiliary("used", "bool")
    # Where a clause was written only places a diagnostic. How the proof of a
    # body takes a conditional local apart only proposes evidence.
    if (type == "obligations::ContractVerification") {
        sub(/m_preconditions,/, "m_preconditions" auxiliary("precondition_locations", "std::vector<source::SourceLocation>") ",", members)
        sub(/m_unsafe_regions/, "&" auxiliary("memory_uses", "std::vector<obligations::MemoryDependency>"), members)
    }
    if (type == "obligations::PathCondition")
        members = members auxiliary("local", "std::optional<obligations::DecidedLocal>")
    # The unguarded definition check consumes the expansion dependencies
    # before publication. Version 5 records the bound terms and definitions.
    if (type == "clangbridge::TranslationUnit") {
        members = members auxiliary("deduced_results", "std::vector<clangbridge::DeducedResult>")
        members = members auxiliary("required_index_definitions", "std::map<std::string, source::SourceLocation>")
    }
    # The native interface binds physical validation sites. The scalar
    # certificate requires an empty runtime dependency list (CompilationAbiTrust).
    if (type == "clangbridge::Call")
        sub(/m_validation,/, "m_validation" auxiliary("validation_span", "source::ByteSpan") ",", members)
    if (type == "obligations::ValidationSite")
        members = members auxiliary("offset", "std::size_t")
    if (type == "obligations::RuntimeCheck" || type == "artifact::RuntimeCheck") {
        members = members auxiliary("owner", "std::string")
        members = members auxiliary("offset", "std::size_t")
    }
    # Interface signature digests, diagnostic searches and the trust report's
    # navigation links are outside the scalar observation. Check their position
    # and type just like the unprojected elaboration data above. A function
    # with a stated resource contract has a program or a refusal, and the scalar
    # certificate refuses both (CompilationAstVir). Why a value left by unsafe
    # code is unknown is told in a diagnostic and decides nothing.
    if (type == "clangbridge::Function") {
        sub(/m_throwing_sites/, "&" auxiliary("unknown_causes", "std::unordered_map<std::uint32_t, std::string>"), members)
        sub(/m_resource_refusal/, "&" auxiliary("resource_contract", "std::optional<clangbridge::StatedResourceContract>") \
            auxiliary("interface_type", "std::optional<source::Digest>"), members)
    }
    if (type == "vir::Function") {
        sub(/m_linkage_name/, "&" auxiliary("interface_type", "std::optional<source::Digest>"), members)
        sub(/m_library_models/, "&" auxiliary("memory_uses", "std::vector<vir::MemoryUse>"), members)
    }
    if (type == "obligations::ObligationResult")
        members = members auxiliary("search", "std::optional<diagnostics::CounterexampleSearch>")
    if (type == "obligations::ClaimUse") members = members auxiliary("symbol", "std::string")
    if (type == "obligations::ClaimClosure") {
        members = members auxiliary("evidence_indices", "std::vector<std::size_t>")
        members = members auxiliary("function", "std::optional<vir::FunctionId>")
        members = members auxiliary("memory_uses", "std::vector<obligations::MemoryDependency>")
    }
    if (type == "obligations::Program") {
        sub(/m_obligations/, "&" auxiliary("observations", "obligations::Observations") \
            auxiliary("unknown_causes", "std::map<std::string, std::unordered_map<std::uint32_t, std::string>>"), members)
        sub(/m_guarded/, "&" auxiliary("law_statements", "std::vector<obligations::LawStatement>"), members)
        sub(/m_memory_assumptions/, "&" auxiliary("memory_rules", "std::vector<vir::MemoryAssumption>"), members)
        # The extended form writes recorded_laws last, after the common prefix.
        if (field[1] != "\"OProgram\"" && !sub(/, m_recorded_laws$/, "", members)) exit 1
        sub(/m_proofs/, "&" auxiliary("recorded_laws", "std::vector<obligations::RecordedLaw>"), members)
    }
    rows = rows "    print(" field[1] ", {" names "}, +[]([[maybe_unused]] const " type "& x) {\n"
    # A type read through accessors shows no members to count.
    if (members == "") rows = rows "        static_assert(std::is_empty_v<" type ">);\n"
    else if (!accessors) rows = rows "        [[maybe_unused]] const auto& [" members "] = x;\n"
    rows = rows check "        return Row<" types ">();\n    });\n"
}
/^void Writer::write\(const / { type = $0; sub(/^void Writer::write\(const /, "", type); sub(/&.*$/, "", type); next }
# Expand the two choices made by the production writers. The strings and
# expressions come from the calls themselves, including the variadic suffix.
/^    record\(x\.law \? / {
    text = $0
    if (!sub(/x\.law \? "[A-Za-z]+" : /, "", text)) exit 1
    finish()
    text = $0
    sub(/x\.law \? /, "", text)
    if (!sub(/ : "[A-Za-z]+"/, "", text)) exit 1
    finish()
    next
}
/^        program\("/ && type == "obligations::Program" {
    if (!prefix) exit 1
    text = $0
    sub(/^ *program\(/, "record(", text)
    split(text, parts, "\"")
    text = "record(\"" parts[2] "\", " prefix parts[3]
    finish()
    next
}
/^    record\(/ || /^        record\(tag,/ { text = ""; open = 1 }
open {
    text = text " " $0
    if ($0 ~ /;[[:space:]]*$/) {
        open = 0
        if (type == "obligations::Program") {
            prefix = text
            if (!sub(/^ *record\(tag, */, "", prefix) || !sub(/, *recorded\.\.\.\); *$/, "", prefix)) exit 1
        } else finish()
    }
}
END {
    if (open || tags == "") exit 1
    if (count != 2) exit 1
    for (i = 1; i <= count; i++) {
        t = ordered[i]
        n = split(substr(alternatives[t], 2), choices, " ")
        if (n != 2) exit 1
        gsub(/"/, "", choices[1]); gsub(/"/, "", choices[2])
        tags = tags "template <> struct Sort<" t "> { static std::string text() { return \"(SChoice " \
            (choices[1] < choices[2] ? choices[1] " " choices[2] : choices[2] " " choices[1]) ")\"; } };\n"
    }
    printf "%s\nvoid rows() {\n%s}\n", tags, rows
}
