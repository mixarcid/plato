/* The C half of Plato's JIT runtime (see PlatoRuntime.lean): a table from cache key to loaded
   entry point, loading a shared library, and calling an entry point. */
#include <lean/lean.h>
#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* Cache key -> entry point. A linear table: a process loads a few compiled functions. */
#define TABLE_SIZE 1024
static uint64_t keys[TABLE_SIZE];
static void *entries[TABLE_SIZE];
static int count;
/* Lean elaborates on several threads. */
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;

/* The entry point loaded for `key`, or 0. */
LEAN_EXPORT uint64_t plato_rt_lookup(uint64_t key, lean_object *world) {
  void *r = 0;
  pthread_mutex_lock(&mu);
  for (int i = 0; i < count; i++)
    if (keys[i] == key) { r = entries[i]; break; }
  pthread_mutex_unlock(&mu);
  return (uint64_t)(uintptr_t)r;
}

/* Loads the shared library `path`, records its symbol `sym` under `key`, and returns it, or 0. */
LEAN_EXPORT uint64_t plato_rt_load(uint64_t key, b_lean_obj_arg path, b_lean_obj_arg sym,
                                   lean_object *world) {
  void *dl = dlopen(lean_string_cstr(path), RTLD_NOW | RTLD_LOCAL);
  if (!dl) return 0;
  void *f = dlsym(dl, lean_string_cstr(sym));
  if (!f) return 0;
  pthread_mutex_lock(&mu);
  if (count < TABLE_SIZE) { keys[count] = key; entries[count] = f; count++; }
  pthread_mutex_unlock(&mu);
  return (uint64_t)(uintptr_t)f;
}

/* Calls the entry point `void entry(const i64 *args, i64 *ret, uint8_t **bufs)` on the bits in
   `args` and the bytes of the buffers of `reads`, then of `writes`, which the compiled code writes.
   The array `writes` and each of its buffers are copied first unless Lean holds the only reference
   to them, as Lean does before writing to them; so each written buffer is distinct from every
   other buffer passed. Returns the pair of the result's bits and `writes`. */
LEAN_EXPORT lean_obj_res plato_rt_call(uint64_t entry, b_lean_obj_arg args, b_lean_obj_arg reads,
                                       lean_obj_arg writes) {
  if (entry == 0) {
    fprintf(stderr, "plato: calling a compiled function that failed to load\n");
    abort();
  }
  writes = lean_ensure_exclusive_array(writes);
  size_t nr = lean_array_size(reads), nw = lean_array_size(writes);
  uint8_t *ptrs[nr + nw + 1];
  for (size_t k = 0; k < nr; k++) ptrs[k] = lean_sarray_cptr(lean_array_get_core(reads, k));
  for (size_t k = 0; k < nw; k++) {
    lean_object *b = lean_array_get_core(writes, k);
    if (!lean_is_exclusive(b)) {
      lean_object *c = lean_copy_sarray(b, lean_sarray_capacity(b));
      lean_array_set_core(writes, k, c);
      lean_dec(b);
      b = c;
    }
    ptrs[nr + k] = lean_sarray_cptr(b);
  }
  int64_t r = 0;
  ((void (*)(const int64_t *, int64_t *, uint8_t **))(uintptr_t)entry)(
      (const int64_t *)lean_float_array_cptr(args), &r, ptrs);
  lean_object *p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, lean_box_uint64((uint64_t)r));
  lean_ctor_set(p, 1, writes);
  return p;
}
