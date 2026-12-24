package me.seancassidy.verifiedjson;

import java.io.BufferedInputStream;
import java.io.BufferedWriter;
import java.io.DataInputStream;
import java.io.EOFException;
import java.io.IOException;
import java.io.OutputStreamWriter;
import java.nio.ByteBuffer;
import java.nio.charset.CharacterCodingException;
import java.nio.charset.StandardCharsets;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import java.util.function.Supplier;

/** Prints what this package makes of each document on standard input, in the form python/tests/compare.py describes. */
final class Canon {
  /** Text that belongs to the output, not to a value. */
  private static final class Mark {
    final String text;

    Mark(String text) {
      this.text = text;
    }
  }

  private static final Object NULL = new Object();

  private static String hex(String text) {
    StringBuilder out = new StringBuilder();
    for (byte b : text.getBytes(StandardCharsets.UTF_8)) out.append(Character.forDigit(b >> 4 & 15, 16)).append(Character.forDigit(b & 15, 16));
    return out.toString();
  }

  private static String canon(Supplier<Object> parse) {
    Object value;
    try {
      value = parse.get();
    } catch (JsonException e) {
      return "!" + e.offset() + " " + e.getMessage();
    }
    StringBuilder out = new StringBuilder();
    Deque<Object> todo = new ArrayDeque<>(); // It can't hold null.
    todo.push(value == null ? NULL : value);
    while (!todo.isEmpty()) {
      value = todo.pop();
      List<Object> next = new ArrayList<>();
      if (value instanceof Mark) {
        out.append(((Mark) value).text);
      } else if (value == NULL) {
        out.append('n');
      } else if (value instanceof Boolean) {
        out.append((boolean) value ? 't' : 'f');
      } else if (value instanceof JsonNumber) {
        out.append('#').append(value);
      } else if (value instanceof String) {
        out.append('"').append(hex((String) value));
      } else if (value instanceof List) {
        out.append('[');
        for (Object item : (List<?>) value) {
          next.add(item == null ? NULL : item);
          next.add(new Mark(","));
        }
        next.add(new Mark("]"));
      } else {
        Map<String, Object> sorted = new TreeMap<>(); // hexadecimal digits sort like the bytes
        ((Map<?, ?>) value).forEach((name, item) -> sorted.put(hex((String) name), item == null ? NULL : item));
        out.append('{');
        sorted.forEach((name, item) -> {
          next.add(new Mark(name + ":"));
          next.add(item);
          next.add(new Mark(","));
        });
        next.add(new Mark("}"));
      }
      for (int i = next.size() - 1; i >= 0; i--) todo.push(next.get(i));
    }
    return out.toString();
  }

  public static void main(String[] args) throws IOException {
    DataInputStream in = new DataInputStream(new BufferedInputStream(System.in));
    BufferedWriter out = new BufferedWriter(new OutputStreamWriter(System.out, StandardCharsets.US_ASCII));
    while (true) {
      int size;
      try {
        size = Integer.reverseBytes(in.readInt());
      } catch (EOFException e) {
        break;
      }
      byte[] data = new byte[size];
      in.readFully(data);
      String fromString = "-";
      try {
        String text = StandardCharsets.UTF_8.newDecoder().decode(ByteBuffer.wrap(data)).toString();
        fromString = canon(() -> Json.parse(text));
      } catch (CharacterCodingException e) {
        // not UTF-8, so there is no string
      }
      out.write(canon(() -> Json.parse(data)) + "\t" + fromString + "\t-\t-\n");
      out.flush();
    }
  }
}
