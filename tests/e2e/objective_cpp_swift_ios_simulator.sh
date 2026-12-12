#!/usr/bin/env bash
# RFC 0032: CLI-013, CLI-029, CLI-032, CLI-033
#
# A Swift program calls verified C++L through an Objective-C++ bridge that cppl
# compiles. It also calls a verified function with C linkage, declared in a
# shared header, directly. Both are built and linked for the iOS simulator with
# `xcrun --sdk iphonesimulator`, run on a simulator device with `xcrun simctl`,
# and compared with native compilation; support/swift_bridge.sh describes each
# check. This is skipped (exit 77) everywhere but macOS with the iOS simulator
# SDK and a device that boots, and is validated only in the macOS CI job.
set -euo pipefail

# shellcheck disable=SC2034 # read by swift_bridge.sh
platform=ios-simulator
# shellcheck source=../support/swift_bridge.sh
source "$(dirname "$0")/../support/swift_bridge.sh"
