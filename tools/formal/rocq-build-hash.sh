# Sourced by the Coq scheduler and its worker. Hash output is one hex digest.
coq_hash_file() {
    if [[ $CPPL_COQ_BUILD_HASH == sha256sum ]]; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -d ' ' -f1
}
coq_hash_stream() {
    if [[ $CPPL_COQ_BUILD_HASH == sha256sum ]]; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f1
}
