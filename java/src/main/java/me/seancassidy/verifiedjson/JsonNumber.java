package me.seancassidy.verifiedjson;

import java.math.BigDecimal;

/**
 * A number exactly as the document has it.
 *
 * <p>JSON has no limit on the size or precision of numbers, so converting one can fail. The methods here throw an
 * {@link ArithmeticException} rather than give you a different number. The exception is the rounding to the nearest
 * {@code double} or {@code float}.
 *
 * <p>Two of them are equal if their texts are. So {@code 1.0} and {@code 1} are not.
 */
public final class JsonNumber extends Number {
  private static final long serialVersionUID = 1;

  /** Longer ones are not converted to integers, because {@link BigDecimal} takes quadratic time. */
  private static final int MAX_LENGTH = 1000;

  /** What {@link #toString()} returns. */
  private final String text;

  JsonNumber(String text) {
    this.text = text;
  }

  /**
   * Converts it to a {@code byte}.
   *
   * @throws ArithmeticException as {@link #longValue()} does
   */
  @Override
  public byte byteValue() {
    int value = intValue();
    if (value != (byte) value) throw new ArithmeticException("too large for a byte");
    return (byte) value;
  }

  /**
   * Converts it to a {@code short}.
   *
   * @throws ArithmeticException as {@link #longValue()} does
   */
  @Override
  public short shortValue() {
    int value = intValue();
    if (value != (short) value) throw new ArithmeticException("too large for a short");
    return (short) value;
  }

  /**
   * Converts it to an {@code int}.
   *
   * @throws ArithmeticException if it is not a whole number, too large, or written with more than 1,000 characters
   */
  @Override
  public int intValue() {
    return Math.toIntExact(longValue());
  }

  /**
   * Converts it to a {@code long}.
   *
   * @throws ArithmeticException if it is not a whole number, too large, or written with more than 1,000 characters
   */
  @Override
  public long longValue() {
    if (text.length() > MAX_LENGTH) throw new ArithmeticException("too long to convert");
    boolean digits = text.indexOf('.') < 0 && text.indexOf('e') < 0 && text.indexOf('E') < 0;
    // BigDecimal refuses large exponents, even of a zero.
    if (!digits && text.matches("-?0(\\.0+)?([eE].*)?")) return 0;
    try {
      return digits ? Long.parseLong(text) : new BigDecimal(text).longValueExact();
    } catch (NumberFormatException e) {
      throw new ArithmeticException("not a whole number that fits in a long");
    }
  }

  /**
   * Rounds it to the nearest {@code double}.
   *
   * @throws ArithmeticException if it is too large
   */
  @Override
  public double doubleValue() {
    double value = Double.parseDouble(text);
    if (Double.isInfinite(value)) throw new ArithmeticException("too large for a double");
    return value;
  }

  /**
   * Rounds it to the nearest {@code float}.
   *
   * @throws ArithmeticException if it is too large
   */
  @Override
  public float floatValue() {
    float value = Float.parseFloat(text);
    if (Float.isInfinite(value)) throw new ArithmeticException("too large for a float");
    return value;
  }

  /**
   * Converts it without any loss.
   *
   * <p>For a number of a million digits this takes about ten seconds, and arithmetic with one like {@code 1e999999999}
   * can take longer. Look at the length and the exponent first if you don't trust the document.
   *
   * @return the same number
   * @throws NumberFormatException if the exponent is too large for a {@link BigDecimal}, which happens at about two
   *     billion
   */
  public BigDecimal toBigDecimal() {
    return new BigDecimal(text);
  }

  @Override
  public boolean equals(Object other) {
    return other instanceof JsonNumber && text.equals(((JsonNumber) other).text);
  }

  @Override
  public int hashCode() {
    return text.hashCode();
  }

  /** The number as the document has it. */
  @Override
  public String toString() {
    return text;
  }
}
