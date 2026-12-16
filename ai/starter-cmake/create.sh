#!/bin/sh
# Materialize the CMake starter from the existing single source of truth.
set -eu
[ "$#" -eq 1 ] || { printf 'Usage: sh ai/starter-cmake/create.sh NEW_DIRECTORY\n' >&2; exit 2; }
root=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
# mkdir, not mkdir -p: never merge into or overwrite a preexisting project.
case "$1" in -*) printf 'Use an absolute or ./relative destination\n' >&2; exit 2;; esac
mkdir -- "$1"
cp -- "$root/CMakeLists.txt" "$root/verify.cmake" "$root/check-runtime.cmake" "$root/README.md" "$1/"
cp -- "$root/../starter/main.cpp" "$root/../starter/AGENTS.md" "$root/../starter/.gitignore" "$1/"
