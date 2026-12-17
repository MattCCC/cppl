// Projecting the parameters whose types are written with a placeholder: each
// makes the function a template with a type parameter C++ leaves unnamed, which
// the analysis text names.

#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "projector.hpp"
#include "template_headers.hpp"

#include <algorithm>
#include <cstddef>
#include <string>
#include <utility>
#include <vector>

namespace cppl::frontend::detail::projector {

// C++ gives each placeholder of a parameter list an unnamed type parameter of
// the function, after those of its header. The analysis text declares the same
// template with that parameter written out, so that the probes and the body can
// name it (C++ [dcl.fct]). The program keeps what its author wrote.
//
// A type-constraint that names a parameter cannot stand in the header, where no
// parameter is declared yet. It is written as the trailing requires-clause that
// states it, joined to the one written there, which the header's constraints
// are joined with either way (C++ [temp.constr.decl]).
templates::Header Projector::introduce_placeholders(const std::vector<PlaceholderType>& written,
                                                    const DeclaratorSuffix& suffix, const source::ByteSpan& header,
                                                    std::size_t declaration_offset, const std::string& stem,
                                                    std::vector<PlaceholderName>& names) {
    std::vector<templates::AddedParameter> added;
    std::string required;
    for (const PlaceholderType& placeholder : written) {
        std::string name = stem + "_" + std::to_string(added.size());
        if (placeholder.names_parameter) {
            required += required.empty() ? "" : " && ";
            required += templates::declared_constraint(stream, placeholder.constraint, name, placeholder.pack);
        }
        added.push_back({name,
                         placeholder.names_parameter ? std::string() : spelled_tokens(stream, placeholder.constraint),
                         placeholder.pack});
        edits.push_back(Edit{placeholder.span, name + resume_at(stream, placeholder.span.end())});
        names.push_back({placeholder.span, std::move(name)});
    }
    templates::Header read = templates::read_header(stream, header, added);
    if (added.empty()) {
        return read;
    }
    const std::size_t at = header.length != 0 ? read.list_close : declaration_offset;
    Edit introduced{source::ByteSpan{at, 0},
                    (header.length != 0 ? ", " + templates::parameter_list(added) : read.declared) +
                        resume_at(stream, at)};
    introduced.opens_declaration = true;
    introduced.runtime_constraint = true;
    edits.push_back(std::move(introduced));
    if (!required.empty() && suffix.requires_end != 0) {
        edits.push_back(Edit{source::ByteSpan{suffix.requires_end, 0},
                             " " + required + " && (" + resume_at(stream, suffix.requires_end)});
        edits.back().runtime_constraint = true;
        edits.push_back(Edit{source::ByteSpan{suffix.end, 0}, ")" + resume_at(stream, suffix.end)});
    } else if (!required.empty()) {
        edits.push_back(Edit{source::ByteSpan{suffix.end, 0}, " requires " + required + resume_at(stream, suffix.end)});
        edits.back().runtime_constraint = true;
    }
    return read;
}

// A definition written apart defines the last declaration before it of the same
// name, in the same class, over the same types. Taking another one for it names
// probes that are not that declaration's, which elaboration refuses.
bool Projector::defines_apart(const TemplateDefinition& definition, std::size_t index) const {
    const auto declared_by = [&](const VerifiedFunction& verified) {
        return verified.body_open == 0 && verified.function_name == definition.function_name &&
               verified.class_name == definition.class_name && verified.signature == definition.signature &&
               verified.placeholders.size() == definition.placeholders.size();
    };
    if (!declared_by(syntax.verified_functions[index])) {
        return false;
    }
    // A definition whose placeholders are named is named for one declaration.
    return definition.placeholders.empty() ||
           (syntax.verified_functions[index].declaration_offset < definition.declaration_offset &&
            std::ranges::none_of(
                syntax.verified_functions,
                [&](const VerifiedFunction& other) {
                    return declared_by(other) &&
                           other.declaration_offset > syntax.verified_functions[index].declaration_offset &&
                           other.declaration_offset < definition.declaration_offset;
                }));
}

} // namespace cppl::frontend::detail::projector
