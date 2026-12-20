#!/bin/sh
#
# Reproduce a Linux CI environment locally, through Docker.
#
# Usage:
#
#   tools/ci/linux.sh gcc
#   tools/ci/linux.sh clang
#   tools/ci/linux.sh interop
#   tools/ci/linux.sh quality
#   tools/ci/linux.sh asan
#   tools/ci/linux.sh formal [jobs] [stress-shards]
#   tools/ci/linux.sh formal-full [jobs] [stress-shards]
#   tools/ci/linux.sh coq|coq-clean|coq-profile|native-kernel [jobs]
#   tools/ci/linux.sh coq-module [jobs] MODULE
#   CPPL_FORMAL_CACHE=1 tools/ci/linux.sh formal [jobs] [stress-shards]
#
# Docker needs host-level commands, which is the only reason this script
# exists. It builds the image, mounts the repository, and runs the commands
# GitHub runs for that job (tools/ci/run-preset.sh). It contains no compiler
# flags and no test list -- a difference between this and the workflow would
# defeat its purpose.

set -eu

profile="${1:-}"

case "${profile}" in
    gcc)     preset=ci-linux-gcc ;;
    clang|proof-mutations) preset=ci-linux-clang ;;
    interop) preset=ci-linux-interop ;;
    quality) preset=ci-quality ;;
    asan)    preset=ci-asan ;;
    ubsan)   preset=ci-ubsan ;;
    asan-ubsan) preset=ci-asan-ubsan ;;
    tsan)    preset=ci-tsan ;;
    fuzz)    preset=ci-fuzz ;;
    formal|formal-full|coq|coq-clean|coq-module|coq-profile|native-kernel) preset=ci-formal ;;
    "")
        echo "usage: tools/ci/linux.sh <gcc|clang|interop|quality|asan|ubsan|asan-ubsan|tsan|fuzz|proof-mutations|formal|formal-full|coq|coq-clean|coq-module|coq-profile|native-kernel> [jobs] [stress-shards|module]" >&2
        exit 2
        ;;
    *)
        echo "tools/ci/linux.sh: unknown profile '${profile}'" >&2
        exit 2
        ;;
esac

root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
cd "${root}"

if ! command -v docker >/dev/null 2>&1; then
    echo "tools/ci/linux.sh: docker is not installed." >&2
    echo "Linux CI cannot be reproduced on this host." >&2
    exit 1
fi

if ! docker info >/dev/null 2>&1; then
    echo "tools/ci/linux.sh: the Docker daemon is not running." >&2
    echo "Linux CI cannot be reproduced until it is started." >&2
    exit 1
fi

image=cppl-ci-linux
build_target=ci
formal=0
snapshot=0
cache=0
mount=/workspace/build/ci
if [ "${preset}" = ci-formal ]; then
    formal=1
    # Query the daemon rather than the client (Docker contexts may be remote).
    # Use one native platform for the build and every container invocation.
    # Podman's Docker-compatible CLI reports the engine under Host.
    if ! architecture=$(docker info --format '{{.Architecture}}' 2>/dev/null); then
        architecture=$(docker info --format '{{.Host.Arch}}')
        snapshot=1
    fi
    case "$architecture" in
        x86_64|amd64) platform=linux/amd64 ;;
        aarch64|arm64) platform=linux/arm64 ;;
        *) echo "Unsupported native Rocq Docker architecture: $architecture" >&2; exit 2 ;;
    esac
    if [ -n "${DOCKER_DEFAULT_PLATFORM:-}" ] && [ "$DOCKER_DEFAULT_PLATFORM" != "$platform" ]; then
        echo "Formal CI requires the daemon's native platform $platform; unset DOCKER_DEFAULT_PLATFORM to avoid emulation." >&2
        exit 2
    fi
    export DOCKER_DEFAULT_PLATFORM="$platform"
    printf 'Formal Docker platform: %s (native)\n' "$platform"
    image=cppl-ci-linux-formal
    case "$profile" in
        coq|coq-clean|coq-module|coq-profile)
            image=cppl-ci-linux-rocq
            build_target=rocq-model ;;
    esac
    # The full run also writes build/mutations; isolate that from the host.
    mount=/workspace/build
    jobs="${2:-4}"
    case "${jobs}" in ''|0*|*[!0-9]*) echo 'jobs must be a positive integer' >&2; exit 2 ;; esac
    default_cache=0
    case "$profile" in coq|coq-module) default_cache=1 ;; esac
    cache=${CPPL_FORMAL_CACHE:-$default_cache}
    case "$cache" in 0|1) ;; *) echo 'CPPL_FORMAL_CACHE must be 0 or 1' >&2; exit 2 ;; esac
    case "$profile" in coq-clean|coq-profile) cache=0 ;; esac
    case "$profile" in
        formal|formal-full)
            shards="${3:-8}"
            case "${shards}" in ''|0*|*[!0-9]*) echo 'stress shards must be 1..64' >&2; exit 2 ;; esac
            [ "${shards}" -le 64 ] || { echo 'stress shards must be 1..64' >&2; exit 2; }
            set -- --env "CPPL_FORMAL_MODE=${profile}" --env "CPPL_FORMAL_JOBS=${jobs}" \
                --env "CPPL_COQ_STRESS_SHARDS=${shards}" ;;
        coq-module)
            module=${3:-}
            case "$module" in ''|*[!A-Za-z0-9_]*) echo 'coq-module requires MODULE' >&2; exit 2 ;; esac
            set -- --env "CPPL_COQ_MODULE=$module" ;;
        *) set -- ;;
    esac
    set -- "$@" --env "CPPL_FORMAL_ACTION=$profile" --env "CPPL_COQ_JOBS=$jobs" \
        --env "CPPL_COQ_BOUNDED=${CPPL_COQ_BOUNDED:-0}" \
        --env "CPPL_COQ_KEEP_GOING=${CPPL_COQ_KEEP_GOING:-0}"
    if [ -n "${OCAMLRUNPARAM:-}" ]; then
        set -- "$@" --env "OCAMLRUNPARAM=$OCAMLRUNPARAM"
    fi
elif [ "$profile" = interop ]; then
    image=cppl-ci-linux-interop
    build_target=interop
    set --
elif [ "$profile" = proof-mutations ]; then
    jobs="${2:-4}"
    case "$jobs" in ''|0*|*[!0-9]*) echo 'jobs must be a positive integer' >&2; exit 2 ;; esac
    mount=/workspace/build
    set -- --env "CPPL_MUTATION_JOBS=$jobs"
else
    set --
fi

# The daemon can put the test container outside the calling shell's
# memory cgroup. Pass the limit to that container explicitly. Setting
# memory and memory-plus-swap equal prevents extra swap use.
if [ -n "${CPPL_CI_MEMORY_MIB:-}" ]; then
    case "$CPPL_CI_MEMORY_MIB" in
        0*|*[!0-9]*) echo 'CPPL_CI_MEMORY_MIB must be a positive integer' >&2; exit 2 ;;
    esac
    set -- "$@" --memory "${CPPL_CI_MEMORY_MIB}m" --memory-swap "${CPPL_CI_MEMORY_MIB}m"
fi

DOCKER_BUILDKIT=1 docker build \
    --file docker/ci/Dockerfile \
    --target "$build_target" \
    --build-arg "CPPL_FORMAL=${formal}" \
    --tag "${image}" \
    .

# The build tree lives in a named volume rather than in the mount. A Linux
# build tree written into the host checkout would collide with the host's own
# build/ci directory, and CMake caches absolute paths, so the two would corrupt
# each other. The source is mounted read-write because the build is configured
# from it, but no CI build output reaches the host.
#
# Each run has a volume of its own, normally removed when the run ends. Every run starts
# its preset's tree from scratch anyway, so nothing is lost; one volume shared
# by every run on the host let two runs of one preset -- from two checkouts, or
# two sessions -- delete and rebuild each other's tree while tests ran, so a run
# could test binaries built from sources it was never given.
volume="cppl-ci-linux-build-$(id -u)-$$"
# An optional persistent proof-object cache is separate from the disposable
# CMake/build tree. It is scoped to the invoking user and checkout, not a
# mutable shared CMake tree. The Coq driver verifies keys and artifact bytes.
if [ "$cache" = 1 ]; then
    checkout_key=$(printf '%s' "$root" | git hash-object --stdin)
    cache_volume="cppl-ci-rocq-cache-$(id -u)-${checkout_key}"
    docker volume inspect "$cache_volume" >/dev/null 2>&1 || docker volume create "$cache_volume" >/dev/null
    docker run --rm --user 0:0 --volume "$cache_volume:/coq-cache" "$image" \
        chown "$(id -u):$(id -g)" /coq-cache
    set -- "$@" --volume "$cache_volume:/coq-cache" --env CPPL_COQ_CACHE_DIR=/coq-cache
    printf 'Persistent local Rocq cache: %s\n' "$cache_volume"
fi
if [ "$profile" = coq-profile ]; then
    # The ordinary build volume is still disposable. Retain the timing files
    # on the host, also when the profiler encounters a failing proof.
    mkdir -p "$root/build/formal-profile-docker"
    profile_out=$(mktemp -d "$root/build/formal-profile-docker/run.XXXXXXXX")
    set -- "$@" --volume "$profile_out:/coq-profile"
    printf 'Coq profile output: %s\n' "$profile_out"
fi

# Docker creates a named volume owned by root. The container runs as the
# invoking user -- so that anything written into the source mount stays owned
# by the developer -- which would otherwise leave the build tree unwritable.
# Ownership is fixed once, as root, before the build runs as the user.
docker volume create "${volume}" >/dev/null
cleanup() {
    status=$?
    if [ -n "${files:-}" ]; then rm -f "$files"; fi
    if [ -n "${archive:-}" ]; then rm -f "$archive"; fi
    if [ "${formal}" = 1 ] && [ "${status}" -ne 0 ]; then
        printf 'Formal CI failed; build/log volume retained: %s\n' "${volume}" >&2
        printf 'Inspect: docker run --rm -it -v %s:/build %s bash\n' "${volume}" "${image}" >&2
        printf 'Remove: docker volume rm %s\n' "${volume}" >&2
    else
        docker volume rm --force "${volume}" >/dev/null 2>&1 || true
    fi
    exit "${status}"
}
files=
archive=
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

docker run \
    --rm \
    --user 0:0 \
    --volume "${volume}:/build" \
    "${image}" \
    chown "$(id -u):$(id -g)" /build

if [ "$snapshot" = 1 ]; then
    # Rootless Podman cannot read a private checkout under SELinux. Copy
    # the working sources into the disposable volume without relabelling
    # the checkout or changing its ownership. Keep ignored builds out.
    mkdir -p build
    files=$(mktemp build/ci-files.XXXXXXXX)
    archive=$(mktemp build/ci-source.XXXXXXXX)
    git ls-files -z --cached --others --exclude-standard > "$files"
    tar -cf "$archive" --no-recursion --null -T "$files"
    docker run --rm --interactive --user "$(id -u):$(id -g)" \
        --volume "${volume}:/workspace:U" --workdir /workspace "$image" tar -xf - < "$archive"
    rm -f "$files" "$archive"
    set -- --volume "${volume}:/workspace" "$@"
else
    set -- --volume "${root}:/workspace" --volume "${volume}:${mount}" "$@"
fi

docker run \
    --rm \
    --init \
    --user "$(id -u):$(id -g)" \
    --env "CPPL_CI_PRESET=${preset}" \
    "$@" \
    --workdir /workspace \
    "${image}" \
    sh -c '
        set -eu
        if [ -n "${CPPL_MUTATION_JOBS:-}" ]; then
            cmake --preset "$1"
            exec cmake --build --preset "$1" --target proof-system-mutations
        fi
        case "${CPPL_FORMAL_ACTION:-}" in
            coq) sh tools/formal/check.sh build/formal ;;
            coq-clean) CPPL_COQ_CLEAN=1 sh tools/formal/check.sh build/formal ;;
            coq-module) sh tools/formal/check.sh build/formal --module "$CPPL_COQ_MODULE" ;;
            coq-profile)
                status=0
                CPPL_COQ_CLEAN=1 CPPL_COQ_PROFILE=1 sh tools/formal/check.sh build/formal || status=$?
                for file in build/formal/coq-timing.tsv build/formal/coq-command-timing.tsv build/formal/*.out build/formal/*.err; do
                    if [ -f "$file" ]; then cp "$file" /coq-profile/; fi
                done
                exit "$status" ;;
            native-kernel) bash tools/formal/verify_native_kernel.sh ;;
            *)
                cmake -E rm -rf "build/ci/${1#ci-}"
                sh tools/ci/run-preset.sh "$1" ;;
        esac
    ' sh "${preset}"
