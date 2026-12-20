// SPEC: FFI-001, FFI-008, FFI-011. The JVM supplies the JNI environment.
final class Scores {
    private static native int first(int[] scores);

    private static void check(int[] input, int expected) {
        int[] original = input == null ? null : input.clone();
        if (first(input) != expected) throw new AssertionError();
        if (!java.util.Arrays.equals(input, original)) throw new AssertionError("native call changed the array");
    }

    public static void main(String[] args) {
        System.load(args[0]);
        check(null, -1);
        check(new int[0], -1);
        check(new int[] {Integer.MIN_VALUE}, 0);
        check(new int[] {0}, 0);
        check(new int[] {37, 100}, 37);
        check(new int[] {99, Integer.MIN_VALUE}, 99);
        check(new int[] {100}, 100);
        check(new int[] {101, 0}, 100);
        check(new int[] {Integer.MAX_VALUE}, 100);
    }
}
