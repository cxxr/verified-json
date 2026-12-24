# verified-json for Java

A strict RFC 8259 JSON parser in plain Java, without native code or dependencies. The
part that validates a document is generated from Lean, where it is
[proven](https://github.com/cxxr/verified-json/blob/main/IMPLEMENTATION.md#target-guide) to give the right answer, never to use a
wrong array index and to finish in bounded time. The rest builds Java objects, and is
tested.

```java
import me.seancassidy.verifiedjson.Json;
import me.seancassidy.verifiedjson.JsonNumber;
import java.math.BigDecimal;
import java.util.List;
import java.util.Map;

Map<?, ?> seal = (Map<?, ?>) Json.parse("{\"name\": \"seal\", \"tags\": [1, 2.5]}");
int first = ((JsonNumber) ((List<?>) seal.get("tags")).get(0)).intValue(); // 1

Json.parse(bytes);                    // UTF-8 in a byte[]
Json.parse(text, BigDecimal::new);    // numbers of your choice
Json.parse("{\"a\":1,\"a\":2}");      // JsonException: duplicate object key at index 7
```

`parse` returns `null`, `Boolean`, `String`, `JsonNumber`, `List` or `Map`, in the order
of the document. Lists and maps are yours to change.

It throws a `JsonException`, an unchecked `IllegalArgumentException`, on

- anything RFC 8259 does not allow
- malformed UTF-8, a byte order mark and unpaired surrogates, in the text or as escapes
  such as `"\ud800"`
- a name that an object repeats, also if it is spelled differently, like `"a"` and
  `"\u0061"`

`offset()` is an index into a `String`, or a byte offset into a `byte[]`.

## Numbers

A `JsonNumber` keeps the text of the document. `intValue()`, `longValue()` and the like
throw an `ArithmeticException` if the number is not whole or doesn't fit, rather than give
you another one, and if it has more than 1,000 characters. `doubleValue()` rounds, and
throws if the number is too large.

`toBigDecimal()` is exact. Java takes about ten seconds to make a `BigDecimal` of a
million digits, and arithmetic with one like `1e999999999` can take longer. If you don't
trust the document, look at the length and the exponent first. The same goes for
`BigDecimal::new` as the second argument of `parse`.

A function that you pass there receives the text of each number and returns its value.
What it throws reaches you as it is.

## Limits

- **Size:** a `byte[]` is copied first, since the parser and the code that builds the
  objects have to see the same bytes. A call can need about 90 bytes of memory for each
  byte of input, for example for many tiny objects. Limit the size of input that you
  don't trust. Java 11 and 17 can throw a `NegativeArraySizeException` when they convert
  a `String` of more than 715 million characters to UTF-8, so pass bytes there.
- **Depth:** parsing has no limit. `toString`, `equals` and `hashCode` of a value nested
  thousands of levels deep end in a `StackOverflowError`.
- **Threads:** all methods can be called from several threads at once.

## Building

It needs Java 11 or later and is on Maven Central:

```xml
<dependency>
  <groupId>me.seancassidy</groupId>
  <artifactId>verified-json</artifactId>
  <version>0.1.0</version>
</dependency>
```

With Gradle, use `implementation("me.seancassidy:verified-json:0.1.0")`. In the
[repository](https://github.com/cxxr/verified-json), `make java-test` checks that the
generated class is up to date, and builds and tests the package with Maven.

[Parser.java](src/main/java/me/seancassidy/verifiedjson/Parser.java) is generated. Don't edit it.
The [implementation guide](https://github.com/cxxr/verified-json/blob/main/IMPLEMENTATION.md) says how.
