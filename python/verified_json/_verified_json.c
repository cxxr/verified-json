/* CPython bindings for the verified JSON parser (trusted, not proven). */
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <math.h>
#include "vjson.h"

/* Below this size, switching threads costs more than parsing. */
#define NOGIL_THRESHOLD (64 * 1024)

typedef struct {
  PyObject *error;
} module_state;

static module_state *get_state(PyObject *module) {
  return (module_state *)PyModule_GetState(module);
}

/* An open list or dict while its contents are being built. */
typedef struct {
  PyObject *box;
  PyObject *key; /* the key waiting for its value, or NULL */
  uint32_t end; /* tape index just past the contents */
} frame;

typedef struct {
  PyObject *error, *parse_int, *parse_float;
  const uint8_t *src;
  uint8_t *scratch; /* room for any string or number of the input, and a NUL */
  frame *stack;
  size_t depth, room;
} builder;

static PyObject *fail(PyObject *type, const char *message, size_t offset) {
  PyObject *text = PyUnicode_FromFormat("%s at byte %zu", message, offset);
  if (text == NULL) return NULL;
  PyObject *exc = PyObject_CallOneArg(type, text);
  Py_DECREF(text);
  PyObject *at = exc ? PyLong_FromSize_t(offset) : NULL;
  if (at != NULL && PyObject_SetAttrString(exc, "offset", at) == 0) PyErr_SetObject(type, exc);
  Py_XDECREF(at);
  Py_XDECREF(exc);
  return NULL;
}

static PyObject *make_string(builder *b, vjson_entry e) {
  const uint8_t *s = b->src + e.start + 1;
  size_t n = (size_t)e.stop - e.start - 2;
  if (memchr(s, '\\', n) != NULL) {
    n = (size_t)vjson_unescape(b->scratch, s, n);
    s = b->scratch;
  }
  return PyUnicode_DecodeUTF8((const char *)s, (Py_ssize_t)n, NULL);
}

static PyObject *make_number(builder *b, vjson_entry e) {
  char *text = (char *)b->scratch;
  size_t n = (size_t)e.stop - e.start;
  memcpy(text, b->src + e.start, n);
  text[n] = 0;
  int integer = strpbrk(text, ".eE") == NULL;
  PyObject *hook = integer ? b->parse_int : b->parse_float;
  if (hook != Py_None) return PyObject_CallFunction(hook, "s#", text, (Py_ssize_t)n);
  if (integer) {
    PyObject *value = PyLong_FromString(text, NULL, 10);
    /* CPython limits the digits of an int to keep conversion fast. */
    if (value == NULL && PyErr_ExceptionMatches(PyExc_ValueError)) {
      PyErr_Clear();
      return fail(b->error, "integer has too many digits", e.start);
    }
    return value;
  }
  double value = PyOS_string_to_double(text, NULL, NULL);
  if (value == -1.0 && PyErr_Occurred()) {
    /* CPython cannot convert more than about a billion digits. */
    if (!PyErr_ExceptionMatches(PyExc_ValueError)) return NULL;
    PyErr_Clear();
    return fail(b->error, "number has too many digits", e.start);
  }
  if (isinf(value)) return fail(b->error, "number is out of range", e.start);
  return PyFloat_FromDouble(value);
}

static PyObject *make_value(builder *b, vjson_entry e) {
  switch (b->src[e.start]) {
    case '{': return PyDict_New();
    case '[': return PyList_New(0);
    case '"': return make_string(b, e);
    case 't': Py_RETURN_TRUE;
    case 'f': Py_RETURN_FALSE;
    case 'n': Py_RETURN_NONE;
    default: return make_number(b, e);
  }
}

static int attach(builder *b, PyObject *value) {
  frame *f = &b->stack[b->depth - 1];
  if (f->key == NULL) return PyList_Append(f->box, value);
  int r = PyDict_SetItem(f->box, f->key, value);
  Py_CLEAR(f->key);
  return r;
}

static int push(builder *b, PyObject *box, uint32_t end) {
  if (b->depth == b->room) {
    size_t room = b->room ? 2 * b->room : 16;
    frame *stack = PyMem_Realloc(b->stack, room * sizeof(frame));
    if (stack == NULL) { PyErr_NoMemory(); return -1; }
    b->stack = stack;
    b->room = room;
  }
  b->stack[b->depth++] = (frame){Py_NewRef(box), NULL, end};
  return 0;
}

static void pop(builder *b) {
  frame *f = &b->stack[--b->depth];
  Py_XDECREF(f->key);
  Py_DECREF(f->box);
}

/* Walk the tape once. Nesting lives in b->stack, not in C recursion. The parser
   has already rejected objects that repeat a key. */
static PyObject *build(builder *b, const vjson_entry *tape, uint32_t count) {
  PyObject *root = NULL;
  for (uint32_t i = 0; i < count; i++) {
    while (b->depth && b->stack[b->depth - 1].end == i) pop(b);
    frame *f = b->depth ? &b->stack[b->depth - 1] : NULL;
    if (f != NULL && f->key == NULL && PyDict_CheckExact(f->box)) {
      f->key = make_string(b, tape[i]);
      if (f->key == NULL) goto error;
      continue;
    }
    PyObject *value = make_value(b, tape[i]);
    if (value == NULL) goto error;
    int r = f != NULL ? attach(b, value) : 0;
    uint8_t kind = b->src[tape[i].start];
    if (r == 0 && (kind == '{' || kind == '[')) r = push(b, value, tape[i].stop);
    /* push can reallocate the stack and invalidate f. */
    if (i == 0) root = value;
    else Py_DECREF(value);
    if (r < 0) goto error;
  }
  while (b->depth) pop(b);
  return root;
error:
  while (b->depth) pop(b);
  Py_XDECREF(root);
  return NULL;
}

typedef int32_t (*parser)(vjson_entry *, size_t, const uint8_t *, size_t);
static int32_t run_parse(parser parse, vjson_entry *tape, size_t capacity, const uint8_t *src, size_t n) {
  int32_t r;
  if (n >= NOGIL_THRESHOLD) {
    Py_BEGIN_ALLOW_THREADS
    r = parse(tape, capacity, src, n);
    Py_END_ALLOW_THREADS
  } else {
    r = parse(tape, capacity, src, n);
  }
  return r;
}

static PyObject *vjson_py_loads(PyObject *module, PyObject *args, PyObject *kwargs) {
  static char *names[] = {"", "parse_int", "parse_float", NULL};
  PyObject *data, *owner = NULL, *result = NULL;
  builder b = {.error = get_state(module)->error, .parse_int = Py_None, .parse_float = Py_None};
  vjson_entry *tape = NULL;
  Py_ssize_t n;
  if (!PyArg_ParseTupleAndKeywords(args, kwargs, "O|$OO:loads", names, &data, &b.parse_int, &b.parse_float)) return NULL;
  /* The caller may still change the dict that holds these. */
  Py_INCREF(b.parse_int);
  Py_INCREF(b.parse_float);

  /* Parsing and building both read the input, so it must not change between
     them. str and bytes cannot. Anything else is copied. */
  if (PyUnicode_Check(data)) {
    b.src = (const uint8_t *)PyUnicode_AsUTF8AndSize(data, &n);
    if (b.src == NULL) {
      if (PyErr_ExceptionMatches(PyExc_UnicodeEncodeError)) {
        PyErr_Clear();
        PyErr_SetString(b.error, "string contains a surrogate");
      }
      goto done;
    }
    owner = Py_NewRef(data);
  } else {
    if (PyBytes_CheckExact(data)) owner = Py_NewRef(data);
    else if (PyObject_CheckBuffer(data)) owner = PyBytes_FromObject(data);
    else PyErr_Format(PyExc_TypeError, "expected str or a bytes-like object, not %.200s", Py_TYPE(data)->tp_name);
    if (owner == NULL) goto done;
    b.src = (const uint8_t *)PyBytes_AS_STRING(owner);
    n = PyBytes_GET_SIZE(owner);
  }

  /* Most documents need far fewer entries than bytes. */
  size_t size = (size_t)n, capacity = size / 4 + 64;
  if (size > VJSON_MAX_INPUT) {
    PyErr_SetString(b.error, "input is too large");
    goto done;
  }
  tape = PyMem_New(vjson_entry, capacity);
  if (tape == NULL) { PyErr_NoMemory(); goto done; }
  int32_t r = run_parse(vjson_parse, tape, capacity, b.src, size);
  if (r == 0) {
    PyMem_Free(tape);
    tape = PyMem_New(vjson_entry, size);
    if (tape == NULL) { PyErr_NoMemory(); goto done; }
    capacity = size;
    r = run_parse(vjson_parse, tape, capacity, b.src, size);
  }
  if (r <= 0) { /* not zero: a tape as long as the input is never too short */
    size_t at = vjson_error_offset(r);
    const char *message = "invalid JSON";
    if (at == size) message = "unexpected end of JSON";
    else if (b.src[at] == '"' && run_parse(vjson_parse_allow_duplicates, tape, capacity, b.src, size) > 0) message = "duplicate object key";
    fail(b.error, message, at);
    goto done;
  }
  b.scratch = PyMem_Malloc(size + 1);
  if (b.scratch == NULL) { PyErr_NoMemory(); goto done; }
  result = build(&b, tape, (uint32_t)r);
done:
  PyMem_Free(b.scratch);
  PyMem_Free(b.stack);
  PyMem_Free(tape);
  Py_XDECREF(owner);
  Py_DECREF(b.parse_int);
  Py_DECREF(b.parse_float);
  return result;
}

static PyObject *vjson_py_impl(PyObject *Py_UNUSED(module), PyObject *Py_UNUSED(unused)) {
  return PyUnicode_FromString(vjson_impl());
}

static PyMethodDef vjson_methods[] = {
    {"loads", (PyCFunction)(void (*)(void))vjson_py_loads, METH_VARARGS | METH_KEYWORDS,
     "loads(data, /, *, parse_int=None, parse_float=None)\n--\n\n"
     "Parse strict RFC 8259 JSON from a str or a bytes-like object holding UTF-8.\n\n"
     "Raises verified_json.Error, whose offset attribute is a byte offset into the UTF-8\n"
     "input, on anything malformed, on duplicate object keys and on numbers a\n"
     "float cannot hold. parse_int and parse_float receive the number's text."},
    {"impl", vjson_py_impl, METH_NOARGS, "impl()\n--\n\nName of the implementation in use."},
    {NULL, NULL, 0, NULL},
};

static int vjson_exec(PyObject *module) {
  PyObject *attributes = Py_BuildValue("{s:O}", "offset", Py_None);
  if (attributes == NULL) return -1;
  module_state *st = get_state(module);
  st->error = PyErr_NewExceptionWithDoc("verified_json.Error", "Raised when input is not strict JSON.", PyExc_ValueError, attributes);
  Py_DECREF(attributes);
  if (st->error == NULL) return -1;
  return PyModule_AddObjectRef(module, "Error", st->error);
}

static int vjson_traverse(PyObject *module, visitproc visit, void *arg) {
  Py_VISIT(get_state(module)->error);
  return 0;
}

static int vjson_clear(PyObject *module) {
  Py_CLEAR(get_state(module)->error);
  return 0;
}

static void vjson_free(void *module) { vjson_clear((PyObject *)module); }

static PyModuleDef_Slot vjson_slots[] = {
    {Py_mod_exec, vjson_exec},
#ifdef Py_mod_multiple_interpreters
    {Py_mod_multiple_interpreters, Py_MOD_PER_INTERPRETER_GIL_SUPPORTED},
#endif
    {0, NULL},
};

static struct PyModuleDef vjson_module = {
    PyModuleDef_HEAD_INIT,
    .m_name = "verified_json._verified_json",
    .m_size = sizeof(module_state),
    .m_methods = vjson_methods,
    .m_slots = vjson_slots,
    .m_traverse = vjson_traverse,
    .m_clear = vjson_clear,
    .m_free = vjson_free,
};

PyMODINIT_FUNC PyInit__verified_json(void) { return PyModuleDef_Init(&vjson_module); }
