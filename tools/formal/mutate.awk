# awk -f mutate.awk -v anchor=TEXT -v replacement=TEXT FILE
#
# The file with its one occurrence of the anchor replaced. \n and \t in the
# two stand for the characters, \\ for a backslash; awk's -v already reads
# them so. An anchor that does not occur exactly once is an error.
{ text = text $0 "\n" }
END {
    at = index(text, anchor)
    if (anchor == "" || !at) { print "mutation anchor not found in " FILENAME > "/dev/stderr"; exit 1 }
    rest = substr(text, at + length(anchor))
    if (index(rest, anchor)) { print "mutation anchor is not unique in " FILENAME > "/dev/stderr"; exit 1 }
    printf "%s%s%s", substr(text, 1, at - 1), replacement, rest
}
