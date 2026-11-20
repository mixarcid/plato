/-!
Plato's JIT runtime: compiles the LLVM text of a compiled function with clang into a shared
library, caches it by content in `~/.cache/plato`, loads it, and calls its entry point. It imports
only Lean core and is precompiled, so the editor can run compiled functions. The C half is
`PlatoRuntime/runtime.c`. See "The native boundary" in `docs/SPEC.md`.
-/

namespace Plato.Runtime

/-- The entry point loaded for a cache key, or 0. -/
@[extern "plato_rt_lookup"] opaque lookup (key : UInt64) : BaseIO UInt64

/-- Loads a shared library and records its symbol under the key; returns it, or 0. -/
@[extern "plato_rt_load"] opaque load (key : UInt64) (path sym : @& String) : BaseIO UInt64

/-- Calls an entry point `void entry(const i64 *args, i64 *ret, uint8_t **bufs)` on the bits in
`args` and the bytes of each buffer in `bufs`, and returns the result's bits. The compiled code
only reads these buffers. Aborts if the entry point is 0, which means loading failed. -/
@[extern "plato_rt_call"] opaque call (entry : UInt64) (args : @& FloatArray) (bufs : @& Array ByteArray) : UInt64

/-- Calls an entry point like `call`, with `out` as the last buffer, which the compiled code
writes, and returns the written buffer. `out` is copied first unless Lean holds the only reference
to it. -/
@[extern "plato_rt_call_write"]
opaque callWrite (entry : UInt64) (args : @& FloatArray) (bufs : @& Array ByteArray) (out : ByteArray) :
  ByteArray

/-- Version of the runtime and its calling convention; part of the cache key. -/
def version : String := "plato-runtime-4"

/-- Clang flags: no fast-math, no floating-point contraction, so the code computes the float
model's operations. SLP vectorization is off because on scalar code it adds shuffles that the
Rust baselines' LLVM does not. -/
def clangFlags : Array String :=
  #["-shared", "-fPIC", "-O3", "-ffp-contract=off", "-fno-slp-vectorize", "-Wno-override-module"]

/-- The cache key of an LLVM text: a hash of the text, the flags and the runtime version. -/
def key (text : String) : UInt64 :=
  hash (version ++ "\n" ++ " ".intercalate clangFlags.toList ++ "\n" ++ text)

/-- The cache directory: `$XDG_CACHE_HOME/plato`, or `~/.cache/plato`. -/
def cacheDir : IO System.FilePath := do
  let base ← match ← IO.getEnv "XDG_CACHE_HOME" with
    | some d => pure (System.FilePath.mk d)
    | none => pure (System.FilePath.mk ((← IO.getEnv "HOME").getD "/tmp") / ".cache")
  return base / "plato"

/-- The cached shared library for a key. -/
def libPath (k : UInt64) : IO System.FilePath := do
  let name := String.ofList (Nat.toDigits 16 k.toNat)
  return (← cacheDir) / s!"{name}.so"

/-- Compiles `text` into the cache unless it is there. Concurrent processes compile to their own
temporary files and rename atomically; a cached library is never overwritten. -/
def compile (k : UInt64) (text : String) : IO System.FilePath := do
  let so ← libPath k
  if ← so.pathExists then return so
  let dir ← cacheDir
  IO.FS.createDirAll dir
  let pid ← IO.Process.getPID
  let ll := so.withExtension s!"{pid}.ll"
  let tmp := so.withExtension s!"{pid}.so.tmp"
  IO.FS.writeFile ll text
  let out ← IO.Process.output { cmd := "clang", args := clangFlags ++ #[ll.toString, "-o", tmp.toString] }
  IO.FS.removeFile ll
  if out.exitCode != 0 then throw (IO.userError s!"plato: clang failed:\n{out.stderr}")
  IO.FS.rename tmp so
  return so

/-- The entry point `sym` of `text`, compiled and loaded on first use in this process. -/
def entry (k : UInt64) (text sym : String) : IO UInt64 := do
  let p ← lookup k
  if p != 0 then return p
  let so ← compile k text
  let p ← load k so.toString sym
  if p == 0 then throw (IO.userError s!"plato: cannot load {sym} from {so}")
  return p

/-- `entry` as a pure function, for `entryPure`. On failure it panics and returns 0, and `call`
then aborts. -/
unsafe def entryPureImpl (k : UInt64) (text sym : @& String) : UInt64 :=
  match unsafeBaseIO (entry k text sym).toBaseIO with
  | .ok p => p
  | .error e => panic! s!"{e}"

/-- The entry point of a compiled function. Compiled code evaluates it once; the interpreter
looks it up in the runtime's table on each call. -/
@[implemented_by entryPureImpl]
opaque entryPure (k : UInt64) (text sym : @& String) : UInt64

end Plato.Runtime
