// SPEC: FFI-001, FFI-003, FFI-008, FFI-011. javac -h supplies the ABI.
#include "Scores.h"

#include <jni.h>

verified jint bounded_score(jint value) noexcept
    ensures (result >= 0 && result <= 100)
{
    if (value < 0)
        return 0;
    if (value > 100)
        return 100;
    return value;
}

// Local references stay on the invoking thread. Copy one scalar without
// pinning the array. Leave any pending exception for the JVM to deliver.
extern "C" JNIEXPORT jint JNICALL Java_Scores_first(JNIEnv* env, jclass, jintArray scores) {
    if (!scores || env->ExceptionCheck())
        return -1;
    const jsize count = env->GetArrayLength(scores);
    if (env->ExceptionCheck() || count < 1)
        return -1;
    jint first = 0;
    env->GetIntArrayRegion(scores, 0, 1, &first);
    if (env->ExceptionCheck())
        return -1;
    return bounded_score(first);
}
