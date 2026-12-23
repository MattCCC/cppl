# Replaces the first occurrence of a text and prints the rest as it is:
#
#   awk -v from='(induction 0)' -v to='(induction 1)' -f replace-first.awk FILE
#
# Both are plain text, not patterns. GNU sed does this with the address `0,/re/`,
# which the sed of macOS does not have.
!replaced && (at = index($0, from)) {
    $0 = substr($0, 1, at - 1) to substr($0, at + length(from))
    replaced = 1
}
{ print }
