CPPL ?= cppl
CPPFLAGS ?=
CXXFLAGS ?= -std=c++20 -O2
LDFLAGS ?=

.PHONY: all build check prove explain trust test clean
all: build

# Always invoke cppl, even if an old executable exists. Flag and toolchain
# changes must not silently reuse a previously built application.
build:
	mkdir -p build
	"$(CPPL)" $(CPPFLAGS) $(CXXFLAGS) main.cpp $(LDFLAGS) -o build/app

check:
	"$(CPPL)" check $(CPPFLAGS) $(CXXFLAGS) main.cpp

prove:
	"$(CPPL)" prove $(CPPFLAGS) $(CXXFLAGS) main.cpp

explain:
	"$(CPPL)" explain $(CPPFLAGS) $(CXXFLAGS) main.cpp

trust:
	mkdir -p build
	"$(CPPL)" $(CPPFLAGS) $(CXXFLAGS) main.cpp $(LDFLAGS) -o build/app --cppl-emit-trust-report=build/trust.json

test: check build
	@set -e; result=$$(./build/app valid); test "$$result" = 7
	@set -e; rc=0; result=$$(./build/app invalid) || rc=$$?; test "$$rc" -eq 1; test "$$result" = rejected
	@set -e; rc=0; ./build/app || rc=$$?; test "$$rc" -eq 2

clean:
	rm -rf build
