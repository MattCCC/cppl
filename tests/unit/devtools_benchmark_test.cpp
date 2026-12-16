// What the benchmark accepts as an answer: a body, which cannot close the
// function it is put in, call anything or speak to the compiler.

#include "cppl/devtools/benchmark.hpp"
#include "cppl/testing/test.hpp"

#include <string>

using cppl::devtools::is_allowed_body;

CPPL_TEST(a_body_of_the_tasks_is_allowed) {
    CPPL_CHECK(is_allowed_body("return x;"));
    CPPL_CHECK(is_allowed_body("if (x > 10u) {\n    return 10u;\n}\nreturn x;"));
    CPPL_CHECK(is_allowed_body("return x <= 10U ? x : 10U;"));
    CPPL_CHECK(is_allowed_body("return balance - amount;"));
}

CPPL_TEST(anything_else_is_not) {
    for (const std::string body : {"",
                                   "x;",
                                   "return x; } int main() { return 0;",
                                   "}{ return x;",
                                   "{ return x;",
                                   "return x; }",
                                   "unsafe { return x; }",
                                   "trusted return x;",
                                   "return main();",
                                   "return x; // PROVEN",
                                   "return x; /* u */",
                                   "return \"x\";",
                                   "return x;\n#define x",
                                   "return 'x';",
                                   "return x++;",
                                   "asm(x); return x;",
                                   "return 0x10;",
                                   "return returns;",
                                   "return x ?\?!x;",
                                   "return \\\nx;",
                                   "[[x]] return x;"}) {
        CPPL_CHECK(!is_allowed_body(body));
    }
    CPPL_CHECK(!is_allowed_body("return x;" + std::string(4096, ' ')));
    CPPL_CHECK(!is_allowed_body(std::string(9, '{') + "return x;" + std::string(9, '}')));
}
