/* Runs a fuzz target without libFuzzer: on every file it is given, and on
   random mutations of each. Without coverage to guide it this is a poor fuzzer,
   but it runs wherever the parser does.

     replay FAILED ROUNDS FILE...

   On a failure the input goes to the file FAILED. */
#include <fcntl.h>
#include <signal.h>
#include "fuzz.h"

int LLVMFuzzerTestOneInput(const uint8_t *in, size_t n);
size_t LLVMFuzzerCustomMutator(uint8_t *data, size_t size, size_t max, unsigned seed);

static uint8_t input[LONGEST];
static size_t size;
static unsigned rounds;
static const char *failed;

static void report(int signal_number) {
  int fd = open(failed, O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (fd >= 0 && write(fd, input, size) == (ssize_t)size) fprintf(stderr, "signal %d, input written to %s\n", signal_number, failed);
  _exit(1);
}

/* Stands in for libFuzzer's own mutations. */
size_t LLVMFuzzerMutate(uint8_t *data, size_t n, size_t max) {
  static const char bytes[] = "[]{}\",:\\u0-9.eEtfndD8cC \n";
  size_t at = rnd() % (n + 1);
  uint8_t byte = rnd() % 4 ? (uint8_t)bytes[rnd() % (sizeof bytes - 1)] : (uint8_t)rnd();
  switch (rnd() % 4) {
    case 0: return at;
    case 1: if (at == n) return n; memmove(data + at, data + at + 1, n - at - 1); return n - 1;
    case 2: if (at < n) data[at] = byte; return n;
    default: if (n == max) return n; memmove(data + at + 1, data + at, n - at); data[at] = byte; return n + 1;
  }
}

static void replay(const char *path) {
  static uint8_t seed[LONGEST];
  FILE *f = fopen(path, "rb");
  if (!f) { perror(path); exit(1); }
  size_t n = fread(seed, 1, sizeof seed, f);
  fclose(f);
  for (unsigned i = 0; i <= rounds; i++) {
    memcpy(input, seed, size = n);
    for (unsigned m = 0, few = i ? 1 + i % 5 : 0; m < few; m++) size = LLVMFuzzerCustomMutator(input, size, 4096 > n ? 4096 : n, i * 5 + m);
    LLVMFuzzerTestOneInput(input, size);
  }
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: %s FAILED ROUNDS FILE...\n", *argv); return 2; }
  failed = argv[1];
  rounds = (unsigned)strtoul(argv[2], NULL, 10);
  static const int fatal[] = {SIGABRT, SIGBUS, SIGFPE, SIGILL, SIGSEGV};
  for (size_t i = 0; i < sizeof fatal / sizeof *fatal; i++) signal(fatal[i], report);
  for (int i = 3; i < argc; i++) replay(argv[i]);
  printf("%d inputs passed, with %u mutations of each (%s)\n", argc - 3, rounds, vjson_impl());
  return 0;
}
