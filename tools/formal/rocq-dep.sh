#!/bin/sh
set -eu
exec "${ROCQ:-rocq}" dep "$@"
