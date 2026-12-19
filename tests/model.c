/* Checks the Lean instruction models against a real processor (or QEMU). Every
   vector gives the registers and memory before one instruction, and what the
   model says they are afterwards. Usage: model VECTORS LABELS */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

enum { SLOTS = 64, WINDOW = 256, OFFSET = 1024, MAP = 1 << 16 };
#if UINTPTR_MAX > UINT32_MAX
#define MAP_BASE 0x800000000ull
#else
#define MAP_BASE 0x20000000ul
#endif
#define TABLE_MARK 0x7AB1E0007AB1E000ull /* stands for the table's address */
#define HERE_MARK 0x7D6C5B4Eu            /* stands for the address after a call */

typedef struct {
  uint32_t which, taken;
  uint64_t before[SLOTS], after[SLOTS];
  uint8_t mem_before[WINDOW], mem_after[WINDOW];
} vector;

/* One entry per case: the code, its table and the return address it pushes, or 0. */
typedef struct { void (*run)(uint64_t *); uintptr_t table, here; } entry;
extern const entry model_cases[];
uint64_t model_regs[SLOTS + 2]; /* the last two record which branches were taken */

#if defined(__arm__)
enum { IF_SLOT = 10, UNLESS_SLOT = 11 };
#else
enum { IF_SLOT = SLOTS, UNLESS_SLOT = SLOTS + 1 };
#endif

static uint8_t filler(size_t i) { return (uint8_t)(i * 167 + 13); }

int main(int argc, char **argv) {
  if (argc != 3) return 2;
  FILE *f = fopen(argv[1], "rb"), *names = fopen(argv[2], "r");
  uint32_t head[2];
  if (!f || !names || fread(head, sizeof head, 1, f) != 1) { perror(argv[1]); return 2; }
  char (*label)[400] = calloc(head[0], sizeof *label);
  for (uint32_t i = 0; label && i < head[0]; i++)
    if (fgets(label[i], sizeof *label, names)) label[i][strcspn(label[i], "\n")] = 0;
  uint8_t *map = mmap((void *)MAP_BASE, MAP, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0);
  if (!label || map != (uint8_t *)MAP_BASE) { perror("mmap"); return 2; }
  uint8_t *window = map + OFFSET;
  for (size_t i = 0; i < 4 * OFFSET; i++) map[i] = filler(i);

  unsigned failures = 0;
  static vector v;
  for (uint32_t n = 0; n < head[1]; n++) {
    if (fread(&v, sizeof v, 1, f) != 1) { fprintf(stderr, "short vector file\n"); return 2; }
    const entry *e = &model_cases[v.which];
    int is_condition = !strncmp(label[v.which], "cond ", 5);
    memcpy(window, v.mem_before, WINDOW);
    memcpy(model_regs, v.before, sizeof v.before);
    e->run(model_regs);

    int bad = 0;
    for (int i = 0; i < SLOTS; i++) {
      uint64_t want = v.after[i], got = model_regs[i];
      if (sizeof(void *) == 4 && i < 16) got = (uint32_t)got;
      if (want == TABLE_MARK || (sizeof(void *) == 4 && want == (uint32_t)TABLE_MARK)) want = e->table;
      if (is_condition && (i == IF_SLOT || i == UNLESS_SLOT)) continue;
      if (got != want) {
        if (!bad++) fprintf(stderr, "%s\n", label[v.which]);
        fprintf(stderr, "  register %d: was %016llx, model %016llx, processor %016llx\n", i,
                (unsigned long long)v.before[i], (unsigned long long)want, (unsigned long long)got);
      }
    }
    if (e->here)
      for (int i = 0; i + 4 <= WINDOW; i++) {
        uint32_t w, here = (uint32_t)e->here;
        memcpy(&w, v.mem_after + i, 4);
        if (w == HERE_MARK) memcpy(v.mem_after + i, &here, 4);
      }
    if (memcmp(window, v.mem_after, WINDOW)) {
      if (!bad++) fprintf(stderr, "%s\n", label[v.which]);
      fprintf(stderr, "  memory differs\n");
    }
    for (size_t i = 0; i < 4 * OFFSET; i++)
      if ((i < OFFSET || i >= OFFSET + WINDOW) && map[i] != filler(i)) {
        if (!bad++) fprintf(stderr, "%s\n", label[v.which]);
        fprintf(stderr, "  wrote outside the window at %zu\n", i);
        map[i] = filler(i);
      }
    if (is_condition && (model_regs[IF_SLOT] != v.taken || model_regs[UNLESS_SLOT] != !v.taken)) {
      if (!bad++) fprintf(stderr, "%s\n", label[v.which]);
      fprintf(stderr, "  model %u, branch-if %llu, branch-unless %llu\n", v.taken,
              (unsigned long long)model_regs[IF_SLOT], (unsigned long long)model_regs[UNLESS_SLOT]);
    }
    if (bad && ++failures > 10) break;
  }
  if (failures) { fprintf(stderr, "the model is wrong about at least %u vectors\n", failures); return 1; }
  printf("model agrees with the processor on %u vectors\n", head[1]);
  return 0;
}
