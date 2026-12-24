// Out of layout: `cppl-format --check` refuses this unit. Its case splits
// stand behind the `{` of their body, so formatting changes two things at the
// place where each begins: a line break goes before it, and its header is
// written anew. The unit is short on purpose: the tool once sorted its edits by
// their offsets alone, and a sort of few elements keeps those at one offset in
// the order that damaged the header (format/format_meaning.sh).

struct Slot {
    unsigned count;
};

verified unsigned parts(const Slot& s)
    expects (s.count == 0u)
    ensures (result == 0u)
{decompose s{components( count )=>{}}return s.count;}

proof both(bool b)
    proves (b == b)
{cases b{true=>{refl;}false=>{refl;}}}
