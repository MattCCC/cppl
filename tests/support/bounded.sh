#!/usr/bin/env bash
# Runs one command under hard resource limits: `bounded.sh command [args...]`.
#
# A test that goes wrong must fail, never exhaust the machine running it. A
# compiler stuck writing to a redirected stream once grew one file in the build
# tree to hundreds of gigabytes, and a process orphaned by an interrupted run
# keeps going after CTest has stopped waiting for it. So no file may grow past
# the cap below - the writer is stopped with SIGXFSZ - and no process may use
# more CPU time than the budget below - it is stopped with SIGXCPU. Both limits
# are inherited by everything the command starts, and a limit already lower is
# kept.
set -euo pipefail

# 1 GiB per file, in bash's 1024-byte units. The largest file a test writes is
# the installed compiler, about 500 MB in a debug build with a sanitizer.
readonly max_file_kib=1048576
# Far past what any one process a test starts takes, under a sanitizer too, so
# only a runaway reaches it. A test's own bound is CTest's timeout.
readonly max_cpu_seconds=3600
# One process is known to take more. The library check proves the whole
# mathematical library in one unit, 234 seconds in a plain build, and
# AddressSanitizer slows the prover sixteenfold: about 3950 seconds, measured.
# That test alone, under that sanitizer alone, is given twice the budget, so a
# runaway in it is still stopped.
cpu_seconds=$max_cpu_seconds
if [[ ${CPPL_ASAN_MATH_LIBRARY:-} == 1 && " $* " == *"/tools/math/check.sh "* ]]; then
    cpu_seconds=$((2 * max_cpu_seconds))
fi

lower() {
    local flag="$1" value="$2" current
    current=$(ulimit -S "$flag")
    if [ "$current" = unlimited ] || [ "$current" -gt "$value" ]; then
        ulimit "$flag" "$value"
    fi
}

case "$(uname -s)" in
    MINGW* | MSYS* | CYGWIN*)
        # Windows has no per-process file-size or CPU limit bash can set; the
        # CTest timeout is the only bound there.
        ;;
    *)
        lower -f "$max_file_kib"
        lower -t "$cpu_seconds"
        # The ASan depth test exercises the full internal recursion limit, and
        # the compiler reads a body by recursion as deep as the body is long:
        # its limits are set for the 8 MiB a first thread has, and a sanitizer
        # makes each frame several times larger, so a body at the limit needs
        # between 8 and 16 MiB there. Under AddressSanitizer a test is given
        # 32 MiB, or what the hard limit allows; the hard limit is left alone.
        if [[ ${CPPL_SANITIZER_STACK:-} == 1 ||
            (${CPPL_ASAN_DEPTH_TEST:-} == 1 && ${1##*/} == kernel_limits_test) ]]; then
            current=$(ulimit -S -s)
            maximum=$(ulimit -H -s)
            stack=32768
            if [[ $maximum != unlimited && $maximum -lt $stack ]]; then stack=$maximum; fi
            if [[ $current != unlimited && $current -lt $stack ]]; then ulimit -S -s "$stack"; fi
        fi
        ;;
esac

exec "$@"
