// Formatter tests (formatter_test): where the `where` of a refinement stands
// and how its predicate is laid out there (GRAMMAR.md 14, 49).

#include "cppl/driver/scratch.hpp"
#include "cppl/formatter/format.hpp"
#include "cppl/testing/test.hpp"
#include "formatter_test_support.hpp"

#include <cstddef>
#include <string>

using namespace formatter_test_detail;

using namespace cppl;

namespace {

// `type N...N = unsigned where (self < 10u);`, `columns` wide on one line with
// what follows it there, or the same with its `where` on the next line.
std::string refinement_of(std::size_t columns, bool broken, const std::string& trailing = "") {
    const std::string begin = "type ";
    const std::string base = " = unsigned";
    const std::string where = "where (self < 10u);" + trailing;
    const std::string name(columns - begin.size() - base.size() - where.size() - 1, 'N');
    return begin + name + base + (broken ? "\n    " : " ") + where + "\n";
}

} // namespace

// SPEC: REFINE-001
// A refinement has one layout, wherever its lines were broken: on one line, one
// space before `where` and before its `(`, and none before the `;`.
CPPL_TEST(a_refinement_that_fits_stands_on_one_line) {
    CPPL_CHECK_EQ(formatted_once("type A = unsigned\n"
                                 "    where (self < 10u);\n"
                                 "type B=\n"
                                 "  unsigned\n"
                                 "where\n"
                                 "(\n"
                                 "   self<10u&&\n"
                                 "\n"
                                 "   self!=7u\n"
                                 ")\n"
                                 ";\n"
                                 "type C(unsigned n)=std::map<int,int>where(self.size()<n) ;\n"
                                 "type D = int *\n"
                                 "         where (self != nullptr);\n"
                                 "type E = int    where    (self * (self+1) > 0);\n"),
                  "type A = unsigned where (self < 10u);\n"
                  "type B = unsigned where (self < 10u && self != 7u);\n"
                  "type C(unsigned n) = std::map<int, int> where (self.size() < n);\n"
                  "type D = int* where (self != nullptr);\n"
                  "type E = int where (self * (self + 1) > 0);\n");
}

// A comment behind the `;` takes room on the line, as it does in C++.
CPPL_TEST(a_refinement_stands_on_one_line_up_to_the_column_limit) {
    for (const std::string& trailing : {std::string(), std::string(" // a digit")}) {
        CPPL_CHECK_EQ(formatted_once(refinement_of(120, true, trailing)), refinement_of(120, false, trailing));
        CPPL_CHECK_EQ(formatted_once(refinement_of(121, false, trailing)), refinement_of(121, true, trailing));
        for (const std::string& canonical : {refinement_of(120, false, trailing), refinement_of(121, true, trailing)}) {
            CPPL_CHECK(document_result(canonical).edits.empty());
        }
    }
}

// SPEC: REFINE-001
// Below a declaration that does not fit, the predicate is broken as an
// expression that begins there, and so is a call that is all of it.
CPPL_TEST(a_refinement_too_long_for_one_line_breaks_before_its_where) {
    CPPL_CHECK_EQ(formatted_once("type Bounded=int where(self>0&&a_function_that_is_long(self,self,self)&&"
                                 "another_function_that_is_long(self,self,self)&&self<1000);\n"
                                 "type Listed(int n)=int where(is_a_member_of_the_set_of_all_the_values(self,"
                                 "the_first_of_them(n),the_last_of_them(n),n));\n"
                                 "type Linked=int where(a_function_that_is_long(self,self,self)&&self<10==>"
                                 "another_function_that_is_long(self,self,self)&&self*(self+1)<1000);\n"),
                  "type Bounded = int\n"
                  "    where (self > 0 && a_function_that_is_long(self, self, self) && "
                  "another_function_that_is_long(self, self, self) &&\n"
                  "           self < 1000);\n"
                  "type Listed(int n) = int\n"
                  "    where (is_a_member_of_the_set_of_all_the_values(self, the_first_of_them(n), "
                  "the_last_of_them(n), n));\n"
                  "type Linked = int\n"
                  "    where (a_function_that_is_long(self, self, self) && self < 10 ==>\n"
                  "           another_function_that_is_long(self, self, self) && self * (self + 1) < 1000);\n");
}

// The line width and the indentation of a continuation line are those of the
// configuration, as they are for C++.
CPPL_TEST(a_refinements_lines_are_as_wide_as_the_configuration_says) {
    const driver::ScratchDirectory scratch;
    formatter::FormatRequest request = make_request("type Small=unsigned where(self<10u&&self!=7u);\n"
                                                    "type Tiny=unsigned where(self<10u);\n");
    request.style_config = (scratch.path() / "narrow.clang-format").string();
    CPPL_CHECK(driver::write_scratch_file(request.style_config, "ColumnLimit: 40\nContinuationIndentWidth: 6\n"));
    const formatter::FormatResult result = formatter::format_document(request);
    CPPL_CHECK(result.ok);
    CPPL_CHECK_EQ(apply_edits(request.text, result.edits), "type Small = unsigned\n"
                                                           "      where (self < 10u && self != 7u);\n"
                                                           "type Tiny = unsigned where (self < 10u);\n");
}

// A comment stays between the words it stands between. What follows a line
// comment begins the next line, which is no reason to break before `where`;
// a block comment that keeps the declaration from standing on one line is one.
CPPL_TEST(comments_of_a_refinement_keep_their_place_as_its_where_moves) {
    CPPL_CHECK_EQ(
        formatted_once("type A=int\n"
                       "/* a */\n"
                       "where(self>0);\n"
                       "type B=int // b\n"
                       "where(self>0);\n"
                       "type C=int/* c */ // d\n"
                       "     where/* e */(self>0)/* f */ ;\n"
                       "type D=int\n"
                       "  where(self>0&& // positive\n"
                       "self<10) // and bounded\n"
                       ";\n"
                       "type E=int where(self>0/* one\n"
                       "                          two */&&self<9);\n"
                       "type F=int where(\n"
                       "// positive\n"
                       "self>0);\n"
                       "type Bounded=int where(self>0&& // positive\n"
                       "a_function_that_is_long(self,self,self)&&"
                       "another_function_that_is_long(self,self,self)&&self<1000); // and bounded\n"),
        "type A = int /* a */ where (self > 0);\n"
        "type B = int // b\n"
        "    where (self > 0);\n"
        "type C = int /* c */ // d\n"
        "    where /* e */ (self > 0) /* f */;\n"
        "type D = int where (self > 0 && // positive\n"
        "                    self < 10)  // and bounded\n"
        "    ;\n"
        "type E = int\n"
        "    where (self > 0 /* one\n"
        "                       two */\n"
        "           && self < 9);\n"
        "type F = int where (\n"
        "    // positive\n"
        "    self > 0);\n"
        "type Bounded = int\n"
        "    where (self > 0 && // positive\n"
        "           a_function_that_is_long(self, self, self) && another_function_that_is_long(self, self, self) "
        "&&\n"
        "           self < 1000); // and bounded\n");
}

// A comment after a refinement is aligned with those around it at the column
// its line ends at, joined or broken.
CPPL_TEST(comments_after_a_refinement_are_aligned_at_its_end) {
    CPPL_CHECK_EQ(formatted_once("type A=int where(self>0); // positive\n"
                                 "int next=1; // the next\n"
                                 "\n"
                                 "type Listed(int n)=int where(is_a_member_of_the_set_of_all_the_values(self,"
                                 "the_first_of_them(n),the_last_of_them(n),n)); // set\n"
                                 "int last=1; // the last\n"
                                 "\n"
                                 "type Bounded=int where(self>0&&a_function_that_is_long(self,self,self)&&"
                                 "another_function_that_is_long(self,self,self)&&self<1000); // bounded\n"
                                 "int more=1; // one more\n"),
                  "type A = int where (self > 0); // positive\n"
                  "int next = 1;                  // the next\n"
                  "\n"
                  "type Listed(int n) = int\n"
                  "    where (is_a_member_of_the_set_of_all_the_values(self, the_first_of_them(n), "
                  "the_last_of_them(n), n)); // set\n"
                  "int last = 1;" +
                      std::string(93, ' ') +
                      "// the last\n"
                      "\n"
                      "type Bounded = int\n"
                      "    where (self > 0 && a_function_that_is_long(self, self, self) && "
                      "another_function_that_is_long(self, self, self) &&\n"
                      "           self < 1000); // bounded\n"
                      "int more = 1;            // one more\n");
}

// A quantified predicate is kept as written, on the line of the base type where
// the declaration fits on one, and below it where it does not, though it may be
// too long for that line too, or where the predicate stands on several lines.
CPPL_TEST(a_quantified_predicate_is_kept_as_its_where_moves) {
    const std::string wide = "(forall(int i){i>self&&a_function_that_is_long(self,self,i)&&"
                             "another_function_that_is_long(self,self,i)&&i<self+1000&&i!=self*2});\n";
    CPPL_CHECK_EQ(formatted_once("type A=int\n"
                                 "    where(forall(int i){i>self}) ;\n"
                                 "type B=int where( forall(int i){\n"
                                 "  i>self} );\n"
                                 "type Spaced(int n)=int where( " +
                                 wide.substr(1) + "type Listed(int n)=int where" + wide),
                  "type A = int where (forall(int i){i>self});\n"
                  "type B = int\n"
                  "    where (forall(int i){\n"
                  "  i>self});\n"
                  "type Spaced(int n) = int\n"
                  "    where " +
                      wide +
                      "type Listed(int n) = int\n"
                      "    where " +
                      wide);
}

// A literal too long for its line is kept whole and begins one, and what is
// around it is laid out, in a clause as in a refinement.
CPPL_TEST(a_literal_too_long_for_its_line_is_kept_whole) {
    const std::string literal = "\"a literal " + std::string(110, 'x') + " that is long\"";
    CPPL_CHECK_EQ(
        formatted_once("type A=T where(self!=" + literal + ");\n" + "law same(T x) proves(x!=" + literal + ");\n"),
        "type A = T\n"
        "    where (\n"
        "        self !=\n"
        "        " +
            literal +
            ");\n"
            "law same(T x)\n"
            "    proves (x !=\n"
            "            " +
            literal + ");\n");
}

// A request that reaches `where` or the predicate lays out all that follows the
// base type, on whichever lines it stands, and nothing else.
CPPL_TEST(a_range_inside_a_refinement_joins_its_where) {
    const std::string input = "type  A = unsigned\n"
                              "  where\n"
                              "  (self<10u);\n"
                              "type  B = unsigned\n"
                              "  where (self<10u);\n";
    CPPL_CHECK_EQ(format_ranges_text(input, {{input.find("(self"), 1}}), "type  A = unsigned where (self < 10u);\n"
                                                                         "type  B = unsigned\n"
                                                                         "  where (self<10u);\n");
    CPPL_CHECK_EQ(format_ranges_text(input, {{0, 1}}), "type A = unsigned\n"
                                                       "  where\n"
                                                       "  (self<10u);\n"
                                                       "type  B = unsigned\n"
                                                       "  where (self<10u);\n");
}

// Nearest negatives: a refinement clang-format is told to leave, one that holds
// a directive and one that is not finished stay as written, and `where` as an
// ordinary name is C++.
CPPL_TEST(a_refinement_without_a_layout_is_left_as_written) {
    for (const std::string kept : {"// clang-format off\n"
                                   "type A=int\n"
                                   "  where(self>0&&\n"
                                   "  self<9);\n"
                                   "// clang-format on\n",
                                   "type A = int where\n"
                                   "#pragma pack(push, 1)\n"
                                   "  (self<10u);\n",
                                   "type A = int\n"
                                   "  where(self>0)\n"}) {
        CPPL_CHECK_EQ(formatted_once(kept), kept);
    }
    CPPL_CHECK_EQ(formatted_once("int f(int where){return\n"
                                 "  where  (1);}\n"),
                  "int f(int where) {\n"
                  "    return where(1);\n"
                  "}\n");
}
