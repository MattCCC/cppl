// SPEC: CXXTYPE-008
// Expanding Z would introduce a comma. SECOND then keeps the injected
// argument, discarding the token with the @ before the driver can see it.
#define SECOND(first, second, ...) second
#define PICK(argument) SECOND(argument, 0, 0)

law domain_argument()
    proves (PICK(@Z) == EXPECT_PICK);

#if PICK(@N)
#define BRANCH 1
#else
#define BRANCH 0
#endif
law domain_branch()
    proves (BRANCH == EXPECT_PICK);
