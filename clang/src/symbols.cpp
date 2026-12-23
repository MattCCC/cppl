#include "symbols.hpp"

#include "cppl/clang/bridge.hpp"
#include "places.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::take;

// What one parse has named.
struct SymbolScope::Table {
    struct Named {
        // Clang's canonical declaration of what was named.
        CXCursor declaration;
        std::string usr;
        std::string symbol;
    };

    // Each declaration named, found by the USR it was asked under and its
    // canonical declaration.
    std::unordered_multimap<std::size_t, Named> named;
    // How many declarations each USR has named.
    std::unordered_map<std::string, std::size_t> carried;
    // Every name given, so none is given twice whatever a USR or a linked
    // symbol spells.
    std::unordered_set<std::string> taken;

    std::string name(CXCursor cursor, std::string usr);
};

namespace {

// The table of each unit a `SymbolScope` stands for. One lock guards the
// tables with it: a unit is named from the thread that parses it and from the
// thread libclang indexes it on, never from both at once, and nothing is
// called under the lock but libclang's own queries of a cursor.
struct Units {
    std::mutex guard;
    std::unordered_map<CXTranslationUnit, SymbolScope::Table*> tables;
};

Units& units() {
    static Units standing;
    return standing;
}

// The symbol the function or variable `declaration` is linked as, or nothing:
// Clang mangles no class, no template and nothing dependent.
std::string mangled(CXCursor declaration) {
    switch (clang_getCursorKind(declaration)) {
        case CXCursor_FunctionDecl:
        case CXCursor_CXXMethod:
        case CXCursor_Constructor:
        case CXCursor_Destructor:
        case CXCursor_ConversionFunction:
        case CXCursor_VarDecl:
            return take(clang_Cursor_getMangling(declaration));
        default:
            return {};
    }
}

} // namespace

std::string SymbolScope::Table::name(CXCursor cursor, std::string usr) {
    const CXCursor declaration = clang_getCanonicalCursor(cursor);
    std::size_t key = std::hash<std::string>{}(usr);
    key ^= std::size_t{clang_hashCursor(declaration)} + 0x9e3779b9U + (key << 6U) + (key >> 2U);
    const auto [first, last] = named.equal_range(key);
    for (auto known = first; known != last; ++known) {
        if (known->second.usr == usr && clang_equalCursors(known->second.declaration, declaration) != 0) {
            return known->second.symbol;
        }
    }
    // The first declaration met under a USR is named by it, as every unit
    // that declares only that one names it. A later one is told apart by the
    // symbol it is linked as, and one with none, or with one already given,
    // by its place among them.
    std::size_t& count = carried[usr];
    std::string symbol = usr;
    if (count != 0) {
        const std::string linkage = mangled(declaration);
        symbol = linkage.empty() ? std::string() : linked_symbol(usr, linkage);
    }
    for (std::size_t place = count + 1; symbol.empty() || !taken.insert(symbol).second; ++place) {
        symbol = usr + "@declared@" + std::to_string(place);
    }
    ++count;
    named.emplace(key, Named{declaration, std::move(usr), symbol});
    return symbol;
}

std::string symbol_of(CXCursor cursor) {
    std::string usr = take(clang_getCursorUSR(cursor));
    if (usr.empty()) {
        return usr;
    }
    Units& all = units();
    const std::scoped_lock lock(all.guard);
    const auto named = all.tables.find(clang_Cursor_getTranslationUnit(cursor));
    if (named == all.tables.end()) {
        return usr;
    }
    return named->second->name(cursor, std::move(usr));
}

std::string linked_symbol(std::string_view usr, std::string_view linkage) {
    std::string symbol(usr);
    symbol += "@linked@";
    symbol += linkage;
    return symbol;
}

std::optional<std::string> erased_symbol(const std::vector<AbiSymbol>& expected, CXCursor definition,
                                         std::string_view linkage) {
    const std::string usr = take(clang_getCursorUSR(definition));
    if (usr.empty()) {
        return std::nullopt;
    }
    const std::string linked = linked_symbol(usr, linkage);
    const auto named = std::ranges::find_if(expected, [&](const AbiSymbol& entry) {
        return entry.linkage == linkage && (entry.symbol == usr || entry.symbol == linked);
    });
    if (named == expected.end()) {
        return std::nullopt;
    }
    return named->symbol;
}

SymbolScope::SymbolScope(CXTranslationUnit unit) : table_(std::make_unique<Table>()), unit_(unit) {
    Units& all = units();
    const std::scoped_lock lock(all.guard);
    all.tables.insert_or_assign(unit_, table_.get());
}

SymbolScope::~SymbolScope() {
    Units& all = units();
    const std::scoped_lock lock(all.guard);
    all.tables.erase(unit_);
}

} // namespace cppl::clangbridge::detail
