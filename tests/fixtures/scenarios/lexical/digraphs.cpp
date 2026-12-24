// SPEC: SRCCOMPAT-001
// `<%`, `%>`, `<:` and `:>` are other spellings of the braces and brackets.

verified unsigned true_index_in_digraphs(unsigned i)
    expects (i < 2u)
    ensures (result <= 2u)
{
    const unsigned a<:2:> = <%1u, 2u%>;
    return a<:i:>;
}

verified unsigned true_body_in_digraphs(unsigned i)
    ensures (result == i)
<%
    return i;
%>
