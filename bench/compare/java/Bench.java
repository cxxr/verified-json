import com.fasterxml.jackson.databind.ObjectMapper;
import com.google.gson.Gson;
import java.io.IOException;
import java.math.BigDecimal;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.List;
import java.util.Map;
import me.seancassidy.verifiedjson.Json;
import me.seancassidy.verifiedjson.JsonNumber;
import net.minidev.json.JSONValue;
import org.json.JSONTokener;

/** Bench PARSER time|probe FILE... */
class Bench {
  interface Parser {
    Object parse() throws Exception;
  }

  static final ObjectMapper JACKSON = new ObjectMapper();
  static final Gson GSON = new Gson();
  static Object kept;

  static String version(String parser) {
    switch (parser) {
      case "Jackson": return com.fasterxml.jackson.databind.cfg.PackageVersion.VERSION.toString();
      case "Gson": return "2.15.0";
      case "fastjson2": return "2.0.66";
      case "org.json": return "20261213";
      case "json-smart": return "2.6.1";
      default: return "";
    }
  }

  /** Bytes for the parsers that take them. The others get a string that was made before the clock starts. */
  static Parser parser(String name, byte[] bytes) {
    String text = new String(bytes, StandardCharsets.UTF_8);
    switch (name) {
      case "verified-json": return () -> Json.parse(bytes);
      case "Jackson": return () -> JACKSON.readValue(bytes, Object.class);
      case "fastjson2": return () -> com.alibaba.fastjson2.JSON.parse(bytes);
      case "Gson": return () -> GSON.fromJson(text, Object.class);
      case "org.json": return () -> new JSONTokener(text).nextValue();
      case "json-smart": return () -> JSONValue.parseWithException(text);
      default: throw new IllegalArgumentException(name);
    }
  }

  static double batch(Parser parser, int calls) throws Exception {
    long start = System.nanoTime();
    for (int i = 0; i < calls; i++) kept = parser.parse();
    return (double) (System.nanoTime() - start) / calls;
  }

  /**
   * Median time of one call in nanoseconds, over batches of at least 20 ms. The virtual machine needs longer than the
   * other languages until it has compiled everything.
   */
  static double time(Parser parser) throws Exception {
    double once = 0;
    for (long start = System.nanoTime(); System.nanoTime() - start < 3_000_000_000L; ) once = batch(parser, 1);
    int calls = (int) (20e6 / Math.min(once, Math.min(batch(parser, 1), batch(parser, 1)))) + 1;
    double[] times = new double[25];
    for (int i = 0; i < times.length; i++) times[i] = batch(parser, calls);
    Arrays.sort(times);
    return times[12];
  }

  static boolean same(Object ours, Object jackson) {
    if (ours instanceof Map) {
      Map<?, ?> a = (Map<?, ?>) ours, b = (Map<?, ?>) jackson;
      return a.size() == b.size() && a.entrySet().stream().allMatch(e -> same(e.getValue(), b.get(e.getKey())));
    }
    if (ours instanceof List) {
      List<?> a = (List<?>) ours, b = (List<?>) jackson;
      if (a.size() != b.size()) return false;
      for (int i = 0; i < a.size(); i++) if (!same(a.get(i), b.get(i))) return false;
      return true;
    }
    if (ours instanceof JsonNumber) return new BigDecimal(ours.toString()).doubleValue() == ((Number) jackson).doubleValue();
    return ours == null ? jackson == null : ours.equals(jackson);
  }

  public static void main(String[] args) throws Exception {
    for (String file : Arrays.asList(args).subList(2, args.length)) {
      byte[] bytes = Files.readAllBytes(Path.of(file));
      Parser parser = parser(args[0], bytes);
      String result;
      if (args[1].equals("time")) {
        if (args[0].equals("verified-json") && !same(parser.parse(), JACKSON.readValue(bytes, Object.class))) throw new IOException("verified-json is wrong about " + file);
        result = Double.toString(time(parser));
      } else {
        try {
          parser.parse();
          result = "accepts";
        } catch (Exception | StackOverflowError e) {
          result = e instanceof StackOverflowError ? "crash" : "rejects";
        }
      }
      System.out.println(String.join("\t", "java", args[0], version(args[0]), Path.of(file).getFileName().toString(), "" + bytes.length, result));
    }
  }
}
