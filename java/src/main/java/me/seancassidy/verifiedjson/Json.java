package me.seancassidy.verifiedjson;

import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;

/**
 * Strict RFC 8259 JSON with a parser verified in Lean.
 *
 * <p>The proofs cover {@code Parser}, which validates the input and records where each value is. This class builds
 * Java objects from that record, and only after the whole input has been accepted. It is tested, not proven.
 *
 * <p>All methods can be called from several threads at once.
 */
public final class Json {
  /** The proofs hold for inputs up to this length. */
  private static final int MAX_INPUT = Integer.MAX_VALUE - 1;

  /** Stands for a surrogate without a partner, which has no UTF-8 form. */
  private static final byte UNPAIRED = (byte) 0xFF;

  private Json() {}

  /**
   * Parses a JSON document.
   *
   * <p>The result is {@code null}, a {@link Boolean}, a {@link String}, a {@link JsonNumber}, a {@link List} or a
   * {@link Map} from strings, in the order of the document. Lists and maps are new, and you may change them.
   *
   * @param text the document
   * @return its value
   * @throws JsonException if the text is not strict JSON. Its offset is an index into {@code text}.
   */
  public static Object parse(String text) {
    return parse(text, JsonNumber::new);
  }

  /**
   * Parses a JSON document, with numbers of your choice.
   *
   * @param text the document
   * @param number makes the value of a number from its exact text, for example {@code BigDecimal::new}. What it throws
   *     reaches you as it is.
   * @return the value of the document, as {@link #parse(String)} describes it
   * @throws JsonException if the text is not strict JSON. Its offset is an index into {@code text}.
   */
  public static Object parse(String text, Function<? super String, ?> number) {
    int unpaired = unpairedSurrogate(text);
    if (unpaired < 0) return parse(text.getBytes(StandardCharsets.UTF_8), true, number);
    // No document has a byte 0xFF, so the parser stops there, or at a mistake before it.
    byte[] src = text.substring(0, unpaired + 1).getBytes(StandardCharsets.UTF_8);
    src[src.length - 1] = UNPAIRED;
    return parse(src, true, number);
  }

  /**
   * Parses a JSON document in UTF-8.
   *
   * @param utf8 the document. It is copied, so it doesn't matter if it changes in the meantime.
   * @return its value, as {@link #parse(String)} describes it
   * @throws JsonException if the bytes are not strict JSON in well-formed UTF-8. Its offset counts bytes.
   */
  public static Object parse(byte[] utf8) {
    return parse(utf8, JsonNumber::new);
  }

  /**
   * Parses a JSON document in UTF-8, with numbers of your choice.
   *
   * @param utf8 the document. It is copied, so it doesn't matter if it changes in the meantime.
   * @param number makes the value of a number from its exact text, for example {@code BigDecimal::new}. What it throws
   *     reaches you as it is.
   * @return the value of the document, as {@link #parse(String)} describes it
   * @throws JsonException if the bytes are not strict JSON in well-formed UTF-8. Its offset counts bytes.
   */
  public static Object parse(byte[] utf8, Function<? super String, ?> number) {
    return parse(utf8.clone(), false, number);
  }

  /** The index of the first surrogate without a partner, or -1. */
  private static int unpairedSurrogate(String text) {
    for (int i = 0; i < text.length(); i++) {
      char c = text.charAt(i);
      if (Character.isSurrogate(c)) {
        if (Character.isLowSurrogate(c) || i + 1 == text.length() || !Character.isLowSurrogate(text.charAt(i + 1))) return i;
        i++;
      }
    }
    return -1;
  }

  private static Object parse(byte[] src, boolean fromString, Function<? super String, ?> number) {
    if (number == null) throw new NullPointerException("number");
    if (src.length > MAX_INPUT) throw new JsonException("input is too large", " at byte ", 0);
    // Most documents need far fewer entries than bytes.
    int capacity = src.length / 4 + 64;
    int[] start = new int[capacity];
    int[] stop = new int[capacity];
    int count = Parser.parse(start, stop, src);
    if (count == 0) {
      start = new int[src.length];
      stop = new int[src.length];
      count = Parser.parse(start, stop, src);
    }
    if (count < 0) {
      int offset = -(count + 1);
      String message = "invalid JSON";
      if (offset == src.length) message = "unexpected end of JSON";
      else if (fromString && src[offset] == UNPAIRED) message = "unpaired surrogate";
      else if (src[offset] == '"' && Parser.parseAllowDuplicates(start, stop, src) > 0) message = "duplicate object key";
      if (fromString) throw new JsonException(message, " at index ", new String(src, 0, offset, StandardCharsets.UTF_8).length());
      throw new JsonException(message, " at byte ", offset);
    }
    return new Builder(src, start, stop, number).build(count);
  }

  /** Walks the tape once. Nesting lives in arrays, not on the call stack. */
  private static final class Builder {
    private final byte[] src;
    private final int[] start;
    private final int[] stop;
    private final Function<? super String, ?> number;

    /** The elements of all open arrays. A list is made when its array closes, at the size it needs. */
    private Object[] values = new Object[16];
    private int top;

    /** For each open array or object but the last: the map or null, the name of its open member, where its elements start, and its last entry. */
    private Object[] maps = new Object[8];
    private String[] names = new String[8];
    private int[] firsts = new int[8];
    private int[] ends = new int[8];
    private int depth;

    /** The same for the last one. */
    private Map<String, Object> map;
    private String name;
    private int first;
    private int end = -1;

    private Object root;

    Builder(byte[] src, int[] start, int[] stop, Function<? super String, ?> number) {
      this.src = src;
      this.start = start;
      this.stop = stop;
      this.number = number;
    }

    Object build(int count) {
      for (int i = 0; ; i++) {
        while (depth > 0 && i == end) close();
        if (i == count) return root;
        if (map != null) name = string(i++);
        switch (src[start[i]]) {
          case '{':
            open(new LinkedHashMap<>(), stop[i]);
            break;
          case '[':
            open(null, stop[i]);
            break;
          case '"':
            put(string(i));
            break;
          case 't':
            put(Boolean.TRUE);
            break;
          case 'f':
            put(Boolean.FALSE);
            break;
          case 'n':
            put(null);
            break;
          default:
            put(number.apply(new String(src, start[i], stop[i] - start[i], StandardCharsets.ISO_8859_1)));
        }
      }
    }

    private void put(Object value) {
      if (map != null) {
        map.put(name, value);
      } else if (depth > 0) {
        if (top == values.length) values = Arrays.copyOf(values, larger(top));
        values[top++] = value;
      } else {
        root = value;
      }
    }

    private void open(Map<String, Object> map, int end) {
      if (depth == maps.length) {
        int length = larger(depth);
        maps = Arrays.copyOf(maps, length);
        names = Arrays.copyOf(names, length);
        firsts = Arrays.copyOf(firsts, length);
        ends = Arrays.copyOf(ends, length);
      }
      maps[depth] = this.map;
      names[depth] = name;
      firsts[depth] = first;
      ends[depth] = this.end;
      depth++;
      this.map = map;
      this.end = end;
      first = top;
    }

    @SuppressWarnings("unchecked")
    private void close() {
      Object value = map;
      if (map == null) {
        value = new ArrayList<>(Arrays.asList(values).subList(first, top));
        top = first;
      }
      depth--;
      map = (Map<String, Object>) maps[depth];
      name = names[depth];
      first = firsts[depth];
      end = ends[depth];
      put(value);
    }

    private static int larger(int length) {
      return length + (length >> 1);
    }

    private String string(int i) {
      int from = start[i] + 1;
      int to = stop[i] - 1;
      for (int at = from; at < to; at++) {
        if (src[at] == '\\') {
          byte[] escaped = Arrays.copyOfRange(src, from, to);
          byte[] text = new byte[escaped.length];
          return new String(text, 0, Parser.unescape(text, escaped), StandardCharsets.UTF_8);
        }
      }
      return new String(src, from, to - from, StandardCharsets.UTF_8);
    }
  }
}
