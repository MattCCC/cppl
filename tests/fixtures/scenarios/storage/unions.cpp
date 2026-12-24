// One member of a union is alive at a time: the one written last. Reading
// another is undefined, whatever bits are there, and a union shares its storage
// among its members, so a write to one changes what the others would show.
//
// SPEC: STORAGE-006, CONSTRUCT-121, DEFINEDBEHAVIOR-013

namespace unions {

union Word {
    unsigned natural;
    int whole;
};

struct Tagged {
    bool is_natural;
    Word word;
};

verified unsigned true_reads_what_it_wrote(Word& w)
    ensures (result == 5u)
{
    w.natural = 5u;
    return w.natural;
}

verified int false_reads_the_other_member(Word& w)
    ensures (result == 5)
{
    w.natural = 5u;
    return w.whole;
}

verified unsigned true_last_write_decides(Word& w)
    ensures (result == 7u)
{
    w.whole = -1;
    w.natural = 7u;
    return w.natural;
}

verified unsigned false_first_member_survives_the_second(Word& w)
    ensures (result == 7u)
{
    w.natural = 7u;
    w.whole = 3;
    return w.natural;
}

// Nothing says which member a caller left alive.
verified unsigned false_reads_what_nobody_wrote(Word& w)
    ensures (result == result)
{
    return w.natural;
}

// A tag beside it is a convention: without a premise about the member that is
// alive, the tag alone allows no read.
verified unsigned false_trusts_the_tag(Tagged& t)
    ensures (result == result)
{
    if (t.is_natural) {
        return t.word.natural;
    }
    return 0u;
}

} // namespace unions
