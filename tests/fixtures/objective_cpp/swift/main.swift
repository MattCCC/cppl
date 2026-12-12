// A Swift program calling verified C++L through the Objective-C++ bridge
// bridge.mm, and the verified function with C linkage scale.h declares
// directly (RFC 0032 CLI-033). Swift is an unchecked caller: it is owed the
// contracts only where it meets their preconditions.

print(CPLBridge.clampedScale(5), CPLBridge.clampedScale(-4), CPLBridge.clampedScale(5000), swift_scale(7))
