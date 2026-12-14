#include "cppl/kernel/types.hpp"

#include <cassert>
#include <cstdint>
#include <string>
#include <vector>

using namespace cppl::kernel;

int main() {
    const Type i8 = Type::integer(8, Signedness::Signed);
    const Type u8 = Type::integer(8, Signedness::Unsigned);
    assert(is_supported(i8) && is_supported(u8));
    assert(!is_supported(Type::integer(0, Signedness::Unsigned)));
    assert(is_supported(Type::integer(0, Signedness::Signed)));
    assert(!is_supported(Type::integer(65, Signedness::Signed)));
    assert(!is_supported(Type::integer(32, static_cast<Signedness>(2))));
    assert(!is_supported(Type::floating(static_cast<FloatFormat>(2))));
    assert(!is_supported(Type{IndexedType{{}, 4}}));
    assert(!is_supported(Type{IndexedType{{i8, u8}, 4}}));
    assert(!is_supported(Type::indexed(i8, 0)));
    assert(!is_supported(Type::indexed(i8, -1)));
    assert(!is_supported(Type::value("", {})));
    assert(is_supported(Type::value(std::string(4096, 'a'), {})));
    assert(!is_supported(Type::value(std::string(4097, 'a'), {})));
    assert(is_supported(Type::value("x", std::vector<Type>(256, i8))));
    assert(!is_supported(Type::value("x", std::vector<Type>(257, i8))));
    Type nested = i8;
    for (unsigned depth = 1; depth <= 64; ++depth) {
        nested = Type::indexed(std::move(nested), 1);
        assert(is_supported(nested));
    }
    nested = Type::indexed(std::move(nested), 1);
    assert(!is_supported(nested));
    // The limit counts nodes across siblings, not just depth or each subtree.
    std::vector<Type> siblings(15, Type::value("x", std::vector<Type>(255, i8)));
    siblings.push_back(Type::value("x", std::vector<Type>(254, i8)));
    assert(is_supported(Type::value("root", siblings))); // 1 + 15*256 + 255
    siblings.back() = Type::value("x", std::vector<Type>(255, i8));
    assert(!is_supported(Type::value("root", siblings))); // 4097
    const Type x = Type::value("a:b", {Type::indexed(i8, 2), Type::floating(FloatFormat::Binary64)});
    const Type y = x;
    const Type z = Type::value("a:b", {Type::indexed(u8, 2), Type::floating(FloatFormat::Binary64)});
    assert(is_supported(x) && is_supported(y) && is_supported(z));
    assert(x == y && x != z);
}
