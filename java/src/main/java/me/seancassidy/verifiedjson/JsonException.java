package me.seancassidy.verifiedjson;

/** Thrown when input is not strict JSON. */
public final class JsonException extends IllegalArgumentException {
  private static final long serialVersionUID = 1;

  /** What {@link #offset()} returns. */
  private final int offset;

  JsonException(String message, String at, int offset) {
    super(message + at + offset);
    this.offset = offset;
  }

  /**
   * Where the problem is.
   *
   * @return the index of the first character that no JSON document could have there, or of the byte if the input was
   *     bytes. It is the length of the input if that ended too early, and the start of the name if an object repeats one.
   */
  public int offset() {
    return offset;
  }
}
