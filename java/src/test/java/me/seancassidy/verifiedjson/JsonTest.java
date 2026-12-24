package me.seancassidy.verifiedjson;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assertions.fail;

import com.fasterxml.jackson.core.JsonFactoryBuilder;
import com.fasterxml.jackson.core.JsonProcessingException;
import com.fasterxml.jackson.core.StreamReadFeature;
import com.fasterxml.jackson.databind.DeserializationFeature;
import com.fasterxml.jackson.databind.json.JsonMapper;
import java.math.BigDecimal;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.function.Function;
import org.junit.jupiter.api.Test;

class JsonTest {
  private static byte[] utf8(String text) {
    return text.getBytes(StandardCharsets.UTF_8);
  }

  private static byte[] bytes(int... values) {
    byte[] result = new byte[values.length];
    for (int i = 0; i < values.length; i++) result[i] = (byte) values[i];
    return result;
  }

  private static JsonException failure(String text) {
    return assertThrows(JsonException.class, () -> Json.parse(text), text);
  }

  private static JsonException failure(byte[] utf8) {
    return assertThrows(JsonException.class, () -> Json.parse(utf8), () -> Arrays.toString(utf8));
  }

  @Test
  void values() {
    String text = " {\"a\":[1,-0,2.5,1e2],\"b\":{\"c\":[]},\"\\u0064\":\"x\\n\\ud83d\\ude00é€😀\",\"e\":[null,true,false],\"\":{}} ";
    for (Object value : new Object[] {Json.parse(text), Json.parse(utf8(text))}) {
      Map<?, ?> map = (Map<?, ?>) value;
      assertEquals(List.of("a", "b", "d", "e", ""), new ArrayList<>(map.keySet()));
      assertEquals("[1, -0, 2.5, 1e2]", map.get("a").toString());
      assertEquals(Map.of("c", List.of()), map.get("b"));
      assertEquals("x\n😀é€😀", map.get("d"));
      assertEquals(Arrays.asList(null, true, false), map.get("e"));
      assertEquals(Map.of(), map.get(""));
    }
    assertNull(Json.parse("null"));
    assertEquals("", Json.parse("\"\""));
    assertEquals(true, Json.parse(" true\n"));
    assertEquals("\ufeff", Json.parse("\"\ufeff\""));
    @SuppressWarnings("unchecked")
    List<Object> list = (List<Object>) Json.parse("[1]");
    list.add("more");
    assertEquals(2, list.size());
  }

  @Test
  void rejectsMalformedInput() {
    Object[][] cases = {
      {"", 0}, {" ", 1}, {"[1,]", 3}, {"[1", 2}, {"[}", 1}, {"{\"a\":1,}", 7}, {"01", 1}, {"1.", 2}, {"NaN", 0}, {"'a'", 0}, {"\"\n\"", 1},
      {"\"\\x\"", 2}, {"\"\\ud800\"", 7}, {"\"\\udc00\"", 4}, {"1 2", 2}, {"[1]//", 3}, {"[\"é😀\",]", 7}, {"\ufeff{}", 0}, {"1\0", 1},
    };
    for (Object[] c : cases) assertEquals(c[1], failure((String) c[0]).offset(), (String) c[0]);
    assertEquals(10, failure(utf8("[\"é😀\",]")).offset());
    assertEquals("unexpected end of JSON at index 2", failure("[1").getMessage());
    assertEquals("invalid JSON at byte 3", failure(utf8("[1,]")).getMessage());
    assertThrows(NullPointerException.class, () -> Json.parse((String) null));
    assertThrows(NullPointerException.class, () -> Json.parse((byte[]) null));
    assertThrows(NullPointerException.class, () -> Json.parse("[1,", null));
  }

  @Test
  void rejectsMalformedUnicode() {
    for (byte[] b : new byte[][] {
      bytes(0xff), bytes(0x80), bytes(0xc0, 0x80), bytes(0xe0, 0x80, 0x80), bytes(0xed, 0xa0, 0x80), bytes(0xf4, 0x90, 0x80, 0x80), bytes(0xf0, 0x9f, 0x98),
    }) {
      byte[] quoted = new byte[b.length + 2];
      quoted[0] = quoted[b.length + 1] = '"';
      System.arraycopy(b, 0, quoted, 1, b.length);
      failure(quoted);
    }
    assertEquals(9, failure("[\"ok\",\"😀\ud800\"]").offset());
    assertEquals(1, failure("\"\udc00\"").offset());
    assertEquals(1, failure("\"\ud800\ud800\udc00\"").offset());
    assertEquals(1, failure("\"\udc00\udc00\"").offset());
    assertEquals("unpaired surrogate at index 0", failure("\ud800").getMessage());
    assertEquals("invalid JSON at index 3", failure("[1,] \ud800").getMessage());
    assertEquals("invalid JSON at index 3", failure("\"\" 😀\udc00").getMessage());
    assertEquals("unpaired surrogate at index 13", failure("{\"a\":1,\"a\":2}\ud800").getMessage());
  }

  @Test
  void rejectsRepeatedNames() {
    assertEquals("duplicate object key at index 7", failure("{\"a\":1,\"a\":2}").getMessage());
    assertEquals(7, failure("{\"é\":1,\"\\u00e9\":2}").offset());
    assertEquals(19, failure("[{\"x\":{\"k\":1,\"j\":2,\"k\":[]}}]").offset());
    assertEquals("[{a=1}, {a=2}]", Json.parse("[{\"a\":1},{\"a\":2}]").toString());
  }

  @Test
  void numbers() {
    String text = "[12345678901234567890, 1.10, 1e999, -0, 9223372036854775807, 1e2, 7]";
    List<?> list = (List<?>) Json.parse(text);
    assertEquals(text, list.toString());
    JsonNumber[] n = list.toArray(new JsonNumber[0]);
    assertThrows(ArithmeticException.class, n[0]::longValue);
    assertEquals(new BigDecimal("12345678901234567890"), n[0].toBigDecimal());
    assertThrows(ArithmeticException.class, n[1]::longValue);
    assertEquals(1.1, n[1].doubleValue());
    assertEquals(1.1f, n[1].floatValue());
    assertThrows(ArithmeticException.class, n[2]::doubleValue);
    assertThrows(ArithmeticException.class, n[2]::floatValue);
    assertThrows(ArithmeticException.class, n[2]::longValue);
    assertEquals(-0.0, n[3].doubleValue());
    assertEquals(0, n[3].longValue());
    assertEquals(Long.MAX_VALUE, n[4].longValue());
    assertThrows(ArithmeticException.class, n[4]::intValue);
    assertEquals(100, n[5].intValue());
    assertEquals(Json.parse("7"), n[6]);
    assertEquals(Json.parse("7").hashCode(), n[6].hashCode());
    assertFalse(Json.parse("7.0").equals(n[6]));
    assertEquals(Long.MIN_VALUE, ((JsonNumber) Json.parse("-9223372036854775808")).longValue());
    for (String large : new String[] {"9223372036854775808", "1e1000000000", "1e99999999999", "9".repeat(1_000_000), "0.5", "1e-99999999999", "1." + "0".repeat(999)}) {
      assertThrows(ArithmeticException.class, ((JsonNumber) Json.parse(large))::longValue);
    }
    assertEquals(1, ((JsonNumber) Json.parse("1." + "0".repeat(998))).longValue());
    for (String zero : new String[] {"0", "-0", "0.0", "0e99999999999", "-0.00E-99999999999"}) {
      assertEquals(0, ((JsonNumber) Json.parse(zero)).longValue());
    }
    assertEquals(1, ((JsonNumber) Json.parse("0.01e2")).longValue());
    JsonNumber[] small = ((List<?>) Json.parse("[127, -128, 128, 32767, -32768, 32768]")).toArray(new JsonNumber[0]);
    assertEquals(127, small[0].byteValue());
    assertEquals(-128, small[1].byteValue());
    assertThrows(ArithmeticException.class, small[2]::byteValue);
    assertEquals(32767, small[3].shortValue());
    assertEquals(-32768, small[4].shortValue());
    assertThrows(ArithmeticException.class, small[5]::shortValue);
    assertEquals(Arrays.asList(new BigInteger("9007199254740993"), null), Json.parse("[9007199254740993,1]", s -> s.equals("1") ? null : new BigInteger(s)));
  }

  @Test
  void functionsMayParseAgainOrChangeTheInput() {
    byte[] src = utf8("{\"é\":[1,\"a\\nb\",2,\"c\\u00e9d\"]}");
    Function<String, Object> number = text -> {
      Arrays.fill(src, (byte) 0xff);
      return Json.parse("[" + text + "]").toString();
    };
    assertEquals(Map.of("é", List.of("[1]", "a\nb", "[2]", "céd")), Json.parse(src, number));
    assertThrows(IllegalStateException.class, () -> Json.parse("[1]", s -> {
      throw new IllegalStateException(s);
    }));
  }

  @Test
  void deepNesting() {
    int depth = 1_000_000;
    Object value = Json.parse("[".repeat(depth) + "]".repeat(depth));
    int levels = 0;
    for (; value != null; levels++) value = ((List<?>) value).isEmpty() ? null : ((List<?>) value).get(0);
    assertEquals(depth, levels);
    // Deeply nested and malformed: what corrupted memory in CVE-2026-143945.
    for (String open : new String[] {"[", "{\"a\":", "[0,{\"a\":0,\"b\":"}) {
      for (String tail : new String[] {"", "}", ",", ":", "x", "\"", "1]}", "{\"a\"", "\"\\ud800\""}) {
        for (int n : new int[] {1, 15, 16, 17, 100, 5000}) failure(open.repeat(n) + tail);
      }
    }
  }

  /** More entries than the first tape has room for, and enough elements for every buffer to grow. */
  @Test
  void manySmallValues() {
    for (String item : new String[] {"1", "[]", "\"\"", "{}", "[[0]]", "{\"\":{\"\":0}}"}) {
      List<?> list = (List<?>) Json.parse("[" + String.join(",", Collections.nCopies(5000, item)) + "]");
      assertEquals(Collections.nCopies(5000, Json.parse(item)), list);
    }
  }

  private static final String[] CHARACTERS = {"a", "\"", "\\", "/", "\n", "\0", "é", "€", "😀", "\ufeff", "\u2028", "\u007f", "\u0080", "\uffff"};

  private static String string(Random random) {
    StringBuilder text = new StringBuilder("\"");
    for (int i = random.nextInt(6); i > 0; i--) {
      String c = CHARACTERS[random.nextInt(CHARACTERS.length)];
      if (random.nextInt(3) == 0 || c.charAt(0) < ' ' || c.equals("\"") || c.equals("\\")) {
        for (char unit : c.toCharArray()) text.append(String.format(random.nextBoolean() ? "\\u%04x" : "\\u%04X", (int) unit));
      } else {
        text.append(c);
      }
    }
    return text.append('"').toString();
  }

  private static String space(Random random) {
    return random.nextInt(4) == 0 ? new String[] {" ", "\n", "\t\r", "  "}[random.nextInt(4)] : "";
  }

  private static String document(Random random, int depth) {
    int kind = random.nextInt(depth > 0 ? 8 : 5);
    String value;
    if (kind == 0) {
      value = new String[] {"null", "true", "false"}[random.nextInt(3)];
    } else if (kind < 3) {
      value = (random.nextBoolean() ? "-" : "") + random.nextInt(1000) + (random.nextBoolean() ? "." + random.nextInt(1000) : "")
          + (random.nextInt(3) == 0 ? "e" + new String[] {"", "+", "-"}[random.nextInt(3)] + random.nextInt(400) : "");
    } else if (kind < 5) {
      value = string(random);
    } else {
      boolean object = kind == 7;
      List<String> items = new ArrayList<>();
      for (int i = random.nextInt(5); i > 0; i--) items.add((object ? space(random) + string(random) + space(random) + ":" : "") + document(random, depth - 1));
      value = (object ? "{" : "[") + (items.isEmpty() ? space(random) : String.join(",", items)) + (object ? "}" : "]");
    }
    return space(random) + value + space(random);
  }

  /** The same for both parsers: numbers as BigDecimal, and objects as lists of members, so that their order counts. */
  private static Object plain(Object value) {
    if (value instanceof JsonNumber) return ((JsonNumber) value).toBigDecimal();
    if (value instanceof BigInteger) return new BigDecimal((BigInteger) value);
    if (value instanceof List) {
      List<Object> list = new ArrayList<>();
      for (Object item : (List<?>) value) list.add(plain(item));
      return list;
    }
    if (value instanceof Map) {
      List<Object> members = new ArrayList<>();
      ((Map<?, ?>) value).forEach((name, item) -> members.add(Arrays.asList(name, plain(item))));
      return members;
    }
    return value;
  }

  /** With an unpaired surrogate put at an index, the error is there or at a mistake that comes before. */
  private static void findsTheFirstMistake(String text, int at) {
    if (at < text.length() && Character.isLowSurrogate(text.charAt(at))) return;
    String want = "unpaired surrogate at index " + at;
    try {
      Json.parse(text);
    } catch (JsonException e) {
      if (e.getMessage().startsWith("invalid") && e.offset() < at) want = e.getMessage();
    }
    assertEquals(want, failure(text.substring(0, at) + '\ud800' + text.substring(at)).getMessage());
  }

  @Test
  void matchesJacksonOnRandomDocumentsAndDamagedOnes() {
    JsonMapper jackson = JsonMapper.builder(new JsonFactoryBuilder()
            .enable(StreamReadFeature.STRICT_DUPLICATE_DETECTION).build())
        .enable(DeserializationFeature.FAIL_ON_TRAILING_TOKENS, DeserializationFeature.USE_BIG_DECIMAL_FOR_FLOATS, DeserializationFeature.USE_BIG_INTEGER_FOR_INTS)
        .build();
    String damage = "[]{}\",:\\0-.eu \né";
    Random random = new Random(1);
    int accepted = 0;
    int rejected = 0;
    for (int n = 0; n < 40_000; n++) {
      String text = document(random, 4);
      if (n % 2 == 1) {
        int at = random.nextInt(text.length() + 1);
        text = text.substring(0, at) + damage.charAt(random.nextInt(damage.length())) + text.substring(Math.min(text.length(), at + random.nextInt(2)));
        text = new String(utf8(text), StandardCharsets.UTF_8); // It may have cut a character in two.
      }
      Object want = null;
      boolean valid = true;
      try {
        want = plain(jackson.readValue(text, Object.class));
      } catch (JsonProcessingException e) {
        valid = false;
      }
      try {
        Object got = plain(Json.parse(text));
        assertTrue(valid, text);
        assertEquals(want, got, text);
        assertEquals(want, plain(Json.parse(utf8(text))), text);
        accepted++;
      } catch (JsonException e) {
        rejected++;
        // Jackson accepts escapes of half a surrogate pair.
        boolean surrogate = e.getMessage().startsWith("invalid") && text.matches("(?s).*\\\\u[dD][89a-fA-F].*");
        if (valid && !surrogate) fail(text + " is " + e.getMessage());
      }
      findsTheFirstMistake(text, random.nextInt(text.length() + 1));
    }
    assertTrue(accepted > 15_000 && rejected > 10_000, accepted + " accepted, " + rejected + " rejected");
  }
}
