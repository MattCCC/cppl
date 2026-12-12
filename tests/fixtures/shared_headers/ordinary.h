/* A shared header with no C++L construct. Words C++L gives a meaning are
 * ordinary identifiers here, so its erased form is the header itself, byte for
 * byte (SPEC.md TU-005, WORD-009). */
#ifndef CPPL_FIXTURE_ORDINARY_H
#define CPPL_FIXTURE_ORDINARY_H

#ifdef __cplusplus
extern "C" {
#endif

struct ordinary_options {
    int verified;
    int expects;
    int ensures;
};

int law(int proof);

#ifdef __cplusplus
}
#endif

#endif
