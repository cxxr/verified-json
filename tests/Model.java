// Checks the Lean model of Java against this JVM. See tests/model.c.
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.List;

final class Model {
  static final int VARIABLES = 17, SLOTS = 64, WINDOW = 256;

  static int[] ints(ByteBuffer file, int at, int count) {
    int[] values = new int[count];
    for (int i = 0; i < count; i++) values[i] = file.getInt(at + 4 * i);
    return values;
  }

  static byte[] bytes(ByteBuffer file, int at, int count) {
    byte[] values = new byte[count];
    for (int i = 0; i < count; i++) values[i] = file.get(at + i);
    return values;
  }

  static int[] variables(ByteBuffer file, int at) {
    int[] values = new int[VARIABLES];
    for (int i = 0; i < VARIABLES; i++) values[i] = file.getInt(at + 8 * i);
    return values;
  }

  public static void main(String[] args) throws Exception {
    List<String> labels = Files.readAllLines(Path.of(args[0], "java.txt"));
    ByteBuffer file = ByteBuffer.wrap(Files.readAllBytes(Path.of(args[0], "java.vec"))).order(ByteOrder.LITTLE_ENDIAN);
    int cases = file.getInt(0), count = file.getInt(4), failures = 0, thrown = 0;
    Method[] methods = new Method[cases];
    for (int k = 0; k < cases; k++) {
      methods[k] = Cases.class.getDeclaredMethod("c" + k, int[].class, byte[].class, byte[].class, byte[].class, int[].class, int[].class);
    }
    for (int n = 0; n < count && failures < 10; n++) {
      int at = 8 + n * (8 + 16 * SLOTS + 2 * WINDOW);
      int which = file.getInt(at), outcome = file.getInt(at + 4), before = at + 8 + 16 * SLOTS, after = before + WINDOW;
      int[] l = variables(file, at + 8), start = ints(file, before + 192, 8), stop = ints(file, before + 224, 8);
      byte[] src = bytes(file, before, 64), table = bytes(file, before + 64, 64), dst = bytes(file, before + 128, 64);
      int got;
      try {
        got = (boolean) methods[which].invoke(null, l, src, table, dst, start, stop) ? 1 : 0;
      } catch (InvocationTargetException e) {
        if (!(e.getCause() instanceof ArrayIndexOutOfBoundsException)) throw e;
        got = 2;
        thrown++;
      }
      boolean same = got == outcome && Arrays.equals(l, variables(file, at + 8 + 8 * SLOTS))
          && Arrays.equals(src, bytes(file, after, 64)) && Arrays.equals(table, bytes(file, after + 64, 64)) && Arrays.equals(dst, bytes(file, after + 128, 64))
          && Arrays.equals(start, ints(file, after + 192, 8)) && Arrays.equals(stop, ints(file, after + 224, 8));
      if (!same) {
        failures++;
        System.err.println(labels.get(which) + "\n  outcome " + got + ", model " + outcome + ", variables " + Arrays.toString(l));
      }
    }
    if (failures > 0) throw new AssertionError("the model is wrong");
    System.out.println("model agrees with " + System.getProperty("java.vm.info") + " on " + count + " vectors, " + thrown + " of them exceptions");
  }
}
