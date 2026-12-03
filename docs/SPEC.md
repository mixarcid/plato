# Plato: Specification

What Plato is and what it must do. [Decisions](#decisions) are settled and change only with the user's approval. [Proposals](#proposals) are the working design and are revised when a ladder rung shows a problem. Lean code here is illustrative, not a committed API.

Related documents:

- [PLAN.md](PLAN.md): the ladder rungs as checklists.
- [TRANSFORMATIONS.md](TRANSFORMATIONS.md): the catalogue of transformations for the molecular dynamics example on CPU.
- [TRACE_lj_U.md](TRACE_lj_U.md): a full example compilation of `lj_U`, stage by stage, down to LLVM.

## Decisions

### Thesis

Write the simplest correct program, or only its specification. Get the fast program through a library of small, proven transformations chosen by directives.

Plato is not a universal compiler. The library grows only as far as needed to compile the example project, molecular dynamics ([lj.lean](../examples/lj.lean)), to code as fast as hand-written Rust, and later to GPU code.

### Architecture

- **Shallow embedding.** At every stage the program is an ordinary Lean term. There are no intermediate languages with their own semantics, with one exception at the very bottom (LLVM).
- **A transformation** takes a Lean term and returns a new term plus a proof that the two are equal. The Lean kernel checks every proof each time a transformation is applied, so a buggy transformation can fail but cannot produce a wrong result silently.
- **A compilation** is a sequence of transformations:
  1. replace spec-only functions, written `Classical.epsilon P` ("some value satisfying `P`"), with simple implementations;
  2. large optimizations that change the algorithm;
  3. smaller optimizations;
  4. lowering to a tiny subset of Lean, called [Base](#base-and-its-loop-functions);
  5. translation of Base to LLVM, also proven.
- **Directives** select the transformations. They are ordinary Lean tactics. A custom directive syntax, and compiling the compilation process itself, come after the transformation library.
- **Transformations stay simple.** They may be slow. They get optimized by the transformations themselves.

### Approximations

Some steps cannot be equalities: real numbers become floats, and an exact ODE solution becomes a discretization.

- An approximation is a named, explicitly approved step. It is never a Lean `axiom`, because most approximations are false as equalities.
- **Always the narrowest approximation possible.** An approximation states one small idealization, and everything around it is proven. There is no opaque "use Verlet" approximation.
- The approximation rules:
  - **`Round64` and `Round32`**: rounding a real to the nearest Float64 (or Float32) leaves it unchanged. These are two different approximations.
  - **`Limit dt`**: a statement "`E h` tends to `L` as `h → 0`" may be replaced by `E dt = L`, or by `E (-dt) = L`. A derivative is such a statement about a difference quotient, so applied inside a spec-only function's predicate this turns a differential equation into a difference equation. Which difference quotient each derivative uses decides the integrator.
- Real-number algebra is done first, where rewrites are exact. Floats come in as late as possible.

### The bottom of the chain

- **Base** is a tiny subset of Lean: first-order functions over machine scalars and byte-array buffers, one per array and referenced only by variables, and loops written with special loop functions.
- **LLVM has a formal semantics in Lean.** There is a Lean data type for LLVM programs and a Lean function that gives a program its meaning. The last transformation produces an LLVM program together with a proof that its meaning equals the Base term. The semantics covers only the LLVM instructions Plato emits and grows on demand.
- **Floats have a simple model of our own.** A Float64 is stored as its 64 bits. Each operation is defined as "do the operation on real numbers, then round". Lean's built-in `Float` is not used in proofs because nothing can be proven about it.

### Parallelism

- CPU first.
- For GPU: the semantics stay sequential. A GPU launch is a parallel-for whose meaning is a sequential loop, and using it requires a proof that iterations touch disjoint memory. One trusted assumption says the GPU behaves like that loop.
- Atomics, shared memory and other multiprocessing techniques are wanted after that. Nothing in the design should rule them out.

### Input and output

- The outside world is modeled as a Lean type `World` holding file contents. An IO program is a pure function `World → World`.
- At the bottom, the LLVM semantics has a table of external functions at POSIX level: `open`, `write`, `close`, and `read` when needed. Each has a defined effect on memory and the world.
- On top, Plato provides high-level functions that mirror Lean's own API (`writeBinFile` and so on), defined in plain Lean from the POSIX-level ones. Compiling them is unfolding definitions.
- Semantically a file write is one whole-buffer write. Streaming is a proven transformation.
- The trajectory harness (PDB and DCD output) is compiled by Plato too.
- Failure rule: the model's operations always succeed; the compiled code aborts if the OS reports an error. The guarantee is "if the program exits normally, the files match the spec".

### The compiled artifact

```lean
plato_native lj_pair_U_compiled := lj_pair_U.s9   -- the last stage, from plato_lower
#eval lj_pair_U_compiled σ ε x1 y1 z1 x2 y2 z2    -- runs native code, in the editor or an executable
```

- The compiled function is an ordinary Lean definition with the type of the last stage, so its certificate is that stage's: it matches the original function up to the approved approximations.
- It is just-in-time compiled. On its first call, in the editor or in an executable, the printed LLVM is compiled by clang to a shared library, which is loaded and called. Clang is needed wherever compiled functions run.
- `encode` and `decode` are Lean functions and are covered by the proofs. `implemented_by` makes the definition run the loaded code; Lean does not check it, so "the native code computes the LLVM semantics of the program" is a trusted claim.
- A compiled IO program is exposed as an ordinary Lean `IO` action. Its guarantee is stated against the `World → World` model, with one trusted claim that the action changes the real file system the way the model says.

### The ladder

Each rung is compiled end to end, with the full chain down to LLVM, before the next starts. A rung is finished only when its compiled code matches a hand-written Rust baseline.

| Rung | Target | What it adds |
|---|---|---|
| 1 | `lj_pair_U` | float approximation, Base, LLVM semantics, the final proof |
| 2 | `lj_U` | sums to loops, data in memory |
| 3 | forces, `-∇ lj_U` | symbolic differentiation, writing output arrays |
| 4a | trajectory, `newton_forward (lj_U σ ε) pos vel (n * dt)` | `Limit dt`, time stepping, a compiled function used inside another compilation |
| 4b | trajectory harness | PDB/DCD output, IO |
| 5 | fast CPU | cutoff, cell lists, neighbor lists |
| 6 | GPU | parallel-for, GPU target |

**Benchmarks.** Every compiled function has a Rust counterpart and a benchmark comparing the two. The README carries a table with the state of each function: whether it compiles, both run times, and the ratio.

## Proposals

### How a transformation is represented

There are three kinds, from simplest to most involved. Most transformations are the first kind.

1. **A lemma.** The transformation is a theorem `lhs = rhs`, possibly with side conditions. Applying it means rewriting with that theorem at a chosen place in the term. Lean's existing rewriting tactics do the work and build the proof. Example: the no-sqrt rewrite for even powers of a norm.
2. **A lemma set with a driver.** Some transformations must walk the term and apply different lemmas depending on what they find, such as converting every arithmetic operation to floats, or differentiating an expression. These are a set of lemmas plus a small procedure that decides which to apply where. The procedure only chooses; the lemmas carry the proof.
3. **A translator.** The Base-to-LLVM step produces a new object (an LLVM program) instead of rewriting a term. It walks the Base term with one lemma per construct, for example "if the loop body compiles to block `B`, then the loop compiles to this loop skeleton around `B`".

**Form of a proven step.** A step relates a function `f` to a new function `g`, and comes in two shapes:

```lean
-- same types on both sides
∀ x, Pre x → f x = g x

-- the representation of the data changes
∀ x, Pre x → f x = decode (g (encode x))
```

`Pre` collects preconditions on the inputs, such as "the arrays fit in memory". Preconditions accumulate along the chain and appear in the final statement.

**Stages are inspectable.** Each stage of a compilation can be saved as a named definition (`lj_U.s3`) and printed. This is how a person or an agent sees what a directive did.

### How an approximation is recorded

**Why not a theorem.** A relation "`a` is approximately `b`" that contains every equality and every use of an approved rule, and is closed under placing terms inside larger contexts, relates everything to everything. Given one real `x` that rounding changes, the context `fun y => if y = x then a else b` turns `x ≈ round x` into `a ≈ b` for any `a` and `b`. A theorem stating it would be true of every program.

**The certificate.** The result of a compilation is a certificate, a piece of data. It is a list of steps from the spec to the compiled function, where each step is one of:

- **an exact step**: a kernel-checked equality, in one of the [two shapes above](#how-a-transformation-is-represented);
- **an approximation step**: a record that names the rule, the place it was applied, and what was replaced by what.

```lean
/-- One use of rule `R` inside the context `ctx`. All three proofs are kernel-checked. -/
structure ApproxStep (R : α → α → Prop) (before after : β) where
  ctx    : α → β
  lhs    : α
  rhs    : α
  ok     : R lhs rhs               -- the rule permits replacing lhs by rhs
  h_pre  : before = ctx lhs
  h_post : after  = ctx rhs
```

A rule is a relation defined in Lean. For example `Round64 a b` holds exactly when `b` is `a` rounded to Float64, and `Limit dt a b` holds when `a` is the limit of some `E h` as `h → 0` and `b` is `E dt`. A rule applied under a loop or function binder uses the rule lifted pointwise.

What this gives:

- **A precise, checked statement.** The compiled function is obtained from the spec by proven equalities, plus replacements permitted by the listed rules at the listed places. Nothing else can have happened.
- **Approval.** A compilation declares the rules it allows. A certificate containing any other rule is rejected.
- **A trust report computed from data.** The report lists each rule, how many times it was used, and where.
- **A path to discharging.** A rule can be given a quantitative meaning (for example a relative error bound for rounding), and a certificate can then be turned into an error-bound theorem where the contexts allow it.

What it does not give: any numerical statement about how close the result is. An approximation is also not small where the program is discontinuous, such as a branch on a float comparison.

**A further rule, `Negligible δ`,** is proposed for cutoffs: a term proven to have absolute value at most `δ` may be replaced by 0.

### The compilation session

A compilation is a sequence of Lean commands, one per stage. Each stage is a definition, so it can be printed with `#print`, and Lean re-checks only the stages after an edit.

```lean
plato_start  lj_pair_U.s0 := lj_pair_U                              -- the spec
plato_stage  lj_pair_U.s1 := lj_pair_U.s0 by unfold lj_pair_U       -- exact: a conv tactic
plato_stage  lj_pair_U.s2 := lj_pair_U.s1 by simp only [even_pow_of_norm …]
plato_restrict lj_pair_U.s5 := lj_pair_U.s4 via enc                 -- inputs become floats
plato_approx lj_pair_U.s6 := lj_pair_U.s5 by round64                -- Round64 at every operation
```

- **Every stage carries a view and a certificate.** The view maps the stage's type back to the type of the starting function, and the certificate is `NAME.cert : Cert START (NAME.view NAME)`. For most stages the view is the identity. The float fold (stage 8c) changes the result type from ℝ to `F64`, and its view is `fun g x => (g x).toReal`.
- **An exact stage** runs a [`conv`](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Targeted-Rewriting-with--conv-/) tactic, which rewrites a term and proves `old = new`. The driver opens the stage's telescope of `fun` and `let` binders itself. It treats let-bound variables as plain variables, runs the tactic on each let value and on the body separately, and rebuilds the proof by congruence. Lemmas never see let values, so `simp` cannot undo `let_intro`.
- **A restriction stage** changes the input type through an encoding `enc`. The starting function becomes `fun x => START (enc x)`, and `Cert.map` carries the whole certificate over unchanged. A chain proven over the reals is reused over float inputs.
- **An approximation stage** runs a driver that picks places and builds one `ApproxStep` per place. The variables in scope at a place that the replaced expression uses become the step's `γ`. Then `ctx lhs` and `ctx rhs` reduce to the old and new terms by beta reduction, so `h_pre`, `h_post` and `ok` are all `rfl`, checked by the kernel.
- **Stage constants** are added as noncomputable definitions with the previous stage's type. Their value is taken from the previous definition, never by unfolding a constant in a tactic. A result with leftover metavariables is an error.
- **The final stage** is a Base term. The translator turns it into an LLVM program, and the compiled definition and its certificate are formed from it.

- **A precondition** is a restriction: `plato_restrict` adds a proof argument, as in `fun N (h : 16 * N * N + 24 * N < 2^64) σ ε pos => PREV N σ ε pos`. Later stages use `h` from their context, and the compiled function takes the proof, so callers state the precondition in the type and a runtime check is the caller's `if h : … then … else …`. No new kind of certificate step is needed. A precondition can also be added over the reals, before the step that needs it: the forces need all particles at distinct positions, because the energy is not differentiable where two coincide and Mathlib's gradient is 0 there.

### The float model

One generic format, `Flt e m`, a structure holding a bit vector of `1 + e + m` bits: sign, `e` exponent bits, `m` mantissa bits. `F64 := Flt 11 52` and `F32 := Flt 8 23`. It is a structure, not a bit vector, so `+` on floats is never integer addition. `F64.ofUInt64` and `F64.toUInt64` convert to the `UInt64` used by memory and by Lean's `Float.toBits`. Defined in [Plato/Float.lean](../Plato/Float.lean).

- **`decode`** is computable: a finite pattern (exponent field not all ones) gives its sign, integer significand `M` and exponent `E`, with the hidden bit and subnormals handled. **`toReal`** is `±M * 2^E`, and 0 for infinities and NaN. The value of a concrete pattern is proven by `decide` on `decode`, then `norm_num`.
- **`ofReal r`** is the finite pattern minimizing the key (distance to `r`, odd mantissa, negative sign) in lexicographic order. This is round-to-nearest, ties to even. Above the largest finite value it gives that value, not infinity.
- **Operations** `add`, `sub`, `mul`, `div` round the real result with `ofReal`, then apply IEEE's sign rule for a zero result: the sign of the real result if it is nonzero, otherwise `sa && sb` for `add`, `sa && !sb` for `sub`, and `sa xor sb` for `mul` and `div`. The sign rule does not change the real value, so `(a + b).toReal = rnd (a.toReal + b.toReal)` and likewise for the others. Division uses Lean's real division, so `x / 0` gives 0.
- **`neg`** flips the sign bit. It is exact and equals LLVM's `fneg` on every pattern; `-x` is lowered to `fneg`, never to `fsub 0, x`.
- **Exact values:** if `b` is finite, `rnd b.toReal = b.toReal`, because a nearest value is at distance 0. This is what `const_exact` uses.
- Comparisons are added with the first cutoff, as `a.toReal < b.toReal`, matching `fcmp olt` for non-NaN inputs.

The trust claim "hardware floats match the float model" is bit for bit, under the precondition that inputs are finite, no division is by zero, and every hardware result is finite. The precondition covers only the values that reach the result: a step after the trajectory's flag turns false still divides, possibly by zero, but its values are never read.

### Base and its loop functions

**Types.** `UInt8`, `UInt32`, `UInt64` (Lean's own fixed-width integers, which wrap on overflow), `Bool`, the modeled floats `F32` and `F64`, buffers (`ByteArray`), and tuples of these.

**Terms.**

- `let` bindings of primitive operations on scalars;
- `if … then … else …`;
- buffer reads and writes, `b.load α off` and `b.store off x`, for any [`Storable`](#memory-model-and-data-layout) type `α`;
- calls to other Base functions, by name (no function values, no closures);
- loops, through one loop function:

```lean
/-- Runs `body` for i = lo, lo+1, …, hi-1, threading a state. No iterations if lo ≥ hi. -/
def Loop.rangeU64 (lo hi : UInt64) (init : S) (body : UInt64 → S → S) : S
```

`Loop.rangeU64` is defined in Lean by ordinary recursion, so it is a normal total function in proofs. The translator turns it into a plain machine loop. The state `S` is a tuple of scalars and buffers. A loop may appear anywhere a value can, including bound by a `let` with more code after it. A bounded `while` with early exit is added when a transformation first needs one.

**Rules that make Base trivially compilable.**

- **Memory accesses are total; bounds are proven when lowering.** `b.load α off` decodes the `size α` bytes at byte `off`, reading 0 past the end, and `b.store off x` past the end leaves `b` unchanged. An out-of-bounds access in LLVM is undefined, so the LLVM semantics gets stuck on one, and the lowering theorem proves every access in bounds from the loop bounds and the preconditions. Base terms carry no proofs, because proofs inside terms block `simp` and `conv` rewriting.
- **Buffers are used linearly.** After `b.store off x`, the old `b` is not used again, so the write can update the buffer in place. If a term breaks this, the translator fails; it cannot produce wrong code.
- **No `Nat`, no reals, no functions as data.** Earlier transformations must have removed them.

**The LLVM side.** An LLVM function is a list of basic blocks. Each block is a list of SSA instructions, each defining a register, followed by a terminator. Operands are registers, function arguments, or constants (a float constant is its bit pattern, a `UInt64`). Registers live in a function `Nat → Option Val`. Values are `i1`, `i64` (a `UInt64`), `ptr` (a memory block and a byte offset into it), `f32` and `f64`. The memory is a list of byte arrays, `Mem := List ByteArray`, one per block, and is part of the interpreter state; the function's buffer arguments are the blocks `0, 1, …`. A list, so a store into a list of symbolic buffers reduces by `rfl`. A block starts with its `phi`s, which all read the registers as they were on entry and choose by the block the state came from. Instructions: the float operations, `fcmp une` (true when either operand is NaN or they differ as numbers, with +0 = -0), wrapping `add` and `mul` on `i64` (no `nsw`/`nuw` flags), `icmp ult`, `and` on `i1`, `getelementptr i8` without `inbounds`, which moves a pointer's offset, and `load` and `store` of a value type, which decode or encode the type's bytes with its `Storable` instance and get stuck unless all of them are inside the pointer's block. Only the primitive value types are loaded and stored; a compound `Storable` type is accessed as several primitive accesses, so a user-defined instance never becomes trusted. Terminators: `br`, conditional `br`, `ret`, and `ret void`. The semantics is an interpreter, structural on a budget of blocks, that gets stuck (`none`) on undefined behavior:

```lean
abbrev LLVM.Result := Option Val × Mem  -- the returned value, if any, and the final memory
def LLVM.step   : Func → List Val → State → Option (State ⊕ Result)  -- one whole block
def LLVM.runFor : Func → List Val → ℕ → State → Option Result  -- structural on fuel
def LLVM.call   : Func → Mem → List Val → ℕ → Option Result
def LLVM.run    : Func → Mem → List Val → Option Result  -- for some budget
```

`run` is deterministic because more fuel never changes a result. A float instruction's result is the model's operation, written `x + y` so it is syntactically the operation in the Base term, so the kernel can run the interpreter on symbolic values and leave the float operations as unevaluated applications. Likewise a stored buffer is `b.store off x` on the Base side and in the interpreter's memory.

**The lowering proof.** `plato_lower` proves that `LLVM.run f mem args` returns the Base term's scalar result and its buffers, where `mem` and `args` are built by the stage's wrapper `let`s. `Exec s t` says execution goes from state `s` to state `t` by whole blocks. Each loop header carries, as `phi`s, every scalar its body or continuation reads: the counter, the scalar parts of the state, and each value computed before the loop that is read later. A buffer in the state is not a `phi`, because its pointer does not change; its contents are a block of the memory. A block therefore reads only the header's `phi`s and registers it set itself, so over an abstract base of registers `R` each register lookup reduces by `rfl`. Each block's step is proven by the kernel running its instructions on symbolic values, with one lemma per load and store, given its bound from `discharge_bounds`. The loop lemma `exec_loop`, proven once by induction, says: if the header's `phi`s and the memory on entry match `lo` and `init`, and every iteration of the body from the header comes back to it matching `i + 1` and `body i s`, then execution reaches the exit matching `Loop.rangeU64 lo hi init body`. The memory at the header is a function of the loop state: the list of buffers, with each buffer in the state at its block. The lemma also carries an invariant on the state, assumed in each iteration and preserved by the body; for Base it says each buffer in the state keeps its size, which follows from `size_store`, so bounds on a buffer in the state can be proven inside the body. Each load and store is proven by its own lemma taking the bound as a hypothesis, so the kernel never unfolds a store. The code after a loop continues in its exit block, reading the header's `phi`s. Nested loops apply the lemma again inside the body.

The printer names registers `%r<n>` and arguments `%a<n>`, marks each buffer argument `noalias`, gives every load and store `align 1`, because the semantics allows any offset and LLVM's default alignment would make a misaligned access undefined, and emits plain `fadd`/`fsub`/`fmul`/`fdiv`/`fneg` with no fast-math flags, which LLVM defines as IEEE round-to-nearest. Negation is `fneg`, never `fsub 0.0, x`, which differs on zero.

**The native boundary.** `plato_native NAME := STAGE` defines `NAME`, equal to `STAGE` by `rfl`, and binds it with `implemented_by` to a wrapper that calls native code:

- **The runtime** is a small library, `PlatoRuntime`, that imports nothing but Lean core and is precompiled, so the editor can call its C functions. It compiles LLVM text with clang (`-O3 -ffp-contract=off -fno-slp-vectorize`: no fast-math, no flush-to-zero, no contraction, so results match the model bit for bit), caches the shared library by a hash of the text in `~/.cache/plato`, loads it with `dlopen`, and keeps a table from hash to function pointer, so later calls only look up the pointer.
- **One calling convention.** Plato prints, next to the function, an entry point `void NAME_entry(ptr args, ptr ret, ptr bufs)` that reads each scalar argument's bits from `args` and each buffer's pointer from `bufs`, calls the function, and writes the scalar result's bits, if any, to `ret`. Buffers are written in place. One C function in the runtime calls any entry point, so the runtime does not grow with each signature.
- **Written buffers are not shared.** The runtime call takes two arrays: the buffers the function only reads, borrowed, then the buffers it writes, owned. It copies each written buffer unless `lean_is_exclusive` says Lean holds the only reference, as Lean itself does before writing to a `ByteArray`. The same object passed twice as written has two references, so both get copied. To avoid copies, the wrapper allocates scratch just before the call and does not use a written input after it. Distinct written buffers are then distinct memory, which the `noalias` marks rely on; read-only buffers may be the same Lean object. Which buffers are written is not trusted from the translator: `plato_native` reads it off the LLVM function, as the pointer arguments that a `store`'s address is computed from, and requires them to be the last pointer parameters.
- **The wrapper** is the last stage's value with the `LLVM.run` call replaced by the runtime call, which passes the scalars' bits and the buffers and returns the scalar result's bits and the written buffers; `nativeResult` puts them back into a `Result`, read buffers first. Everything around the call, such as allocating an output buffer, runs as the ordinary Lean code the proofs are about.

The trusted glue is the runtime (clang invocation, loading, the copy of shared buffers, the call), the entry point's argument unpacking, and the wrapper. Calling native code from Lean costs an allocation and an indirect call, which dominates a function as small as `lj_pair_U`; the benchmarks time the native code itself, called from the Rust driver's loop.

### Memory model and data layout

- **One buffer per array.** Every array lives in its own buffer, a `ByteArray` of size below 2^64. Distinct buffers never overlap, so a write to one cannot change another, and no proof about one array mentions another's addresses.
- **Bytes first; types through `Storable`.** Buffers load and store bytes. A type stored in memory is an instance of the class

  ```lean
  /-- A type stored as a fixed number of bytes. -/
  class Storable (α : Type) where
    size : Nat
    encode : α → Vector UInt8 size
    decode : Vector UInt8 size → α
    decode_encode : ∀ x, decode (encode x) = x
    encode_decode : ∀ v, encode (decode v) = v
  ```

  and `b.load α off` and `b.store off x` decode and encode its bytes at byte offset `off`, little-endian. Instances are added as needed, starting with `F64` and `UInt64`. Byte order is a property of each instance, and that the primitive instances match the target's layout is part of the claim that the LLVM semantics matches real LLVM. The lemmas about loads and stores are proven once for every `Storable` type: the size after a store, a load after a store to the same place, a load after a store to a disjoint place, a store out of bounds, writing back the value already there, and two stores to the same or to disjoint places.
- **Typed arrays.** `PackedArray α n` is a buffer of `n * size α` bytes holding `n` values of `α`, element `k` at byte `size α * k`. `F64Array n` abbreviates `PackedArray F64 n`. A vector of 3D points is stored as `x y z x y z …`.
- **Addresses** are `UInt64` byte offsets within one buffer. In LLVM an access is `getelementptr i8, ptr %b, i64 %off` followed by `load` or `store`.
- **No pointers in memory.** A buffer is referenced only by a Base variable. Data structures link by integer indices, as cell lists and neighbor lists do.
- **Where a buffer lives is decided at lowering.** A buffer passed in from Lean is a pointer argument. A buffer the function returns is allocated by the stage's wrapper `let`s, which run as Lean, and passed in. A buffer created and dropped inside the function becomes an `alloca` when its size is a small constant, and `malloc` and `free` otherwise; allocation inside a function is added when a rung first needs it. Placing a buffer on the stack, or reusing one, is a transformation.
- **What LLVM sees.** Each buffer argument is a separate `noalias` pointer, so LLVM's optimizer knows a store to one buffer does not change loads from another. Two places in the same buffer can still alias as far as LLVM knows; Plato's own transformations keep values in registers where that matters.

### Gradients

A gradient is computed over the reals by lemmas about whole shapes of functions, with Mathlib's derivative lemmas underneath. The force pipeline for `lj_F`:

- **Distinct particles.** A precondition over the reals, `(hd : ∀ i j, i < j → pos i ≠ pos j)`, added by `plato_restrict` before differentiating; each pair's energy is differentiable only away from `‖pos i - pos j‖ = 0`. The float restriction states it componentwise on the floats' real values, `¬ (x i = x j ∧ y i = y j ∧ z i = z j)`, which is decidable because equality of two floats' real values is computed from `decode`, so a caller can check it with `if h : … then … else`. The `via` term turns it into the real form.
- **Pair sums.** `neg_grad_pair_sum` states, for any `φ i j : ℝ → ℝ` with `HasDerivAt (φ i j) (-c i j / 2)` at each pair's squared distance, that minus the gradient of `∑ i, ∑ j with i < j, φ i j (‖p i - p j‖²)` over flattened points is the flattening of `∑ i, ∑ j with i < j, (Pi.single i f - Pi.single j f)` with `f = c i j • (pos i - pos j)`. Each pair's force is computed once, added to `i` and subtracted from `j`. The lemma is general in the number of points and the dimension. With `unflatten_flatten`, the `Function.invFun` of the flattening disappears.
- **`pair_force using c`**, a conv tactic, matches a term against the lemma: it abstracts `‖p i - p j‖ ^ 2` from the summand with `kabstract` to get `φ i j`, and proves the derivative hypothesis at top level, for `i < j`: `grad_symbolic` builds a derivative and its `HasDerivAt` proof, the nonzero side conditions come from `hd`, and the result is matched to `-c i j / 2` by `field_simp` and `ring`. The coefficient `c`, a function of `i`, `j` and the squared distance written in the directive, is how the compilation chooses the form, and so the float operation order, of the force.
- **`grad_symbolic`**, a driver, differentiates a closed-form `ℝ → ℝ` function by structural recursion with one `HasDerivAt` lemma per construct: constants, the variable, `+`, `-`, `*`, `/` (side condition: the denominator is nonzero), `^ n`, negation. It fails on anything else.

### Array results

A function that returns an array, like `lj_F` returning `Positions N`, ends as a Base term that writes an output buffer allocated by its wrapper.

- **Flat updates.** `unflatten3 N : (ℕ → ℝ) →+ (Fin N → ℝ³)` reads a flat function as points, `fun i => !₂[F (3i), F (3i+1), F (3i+2)]`, the layout of `F64Array (3N)`. `single_unflatten3` writes a `Pi.single i v` update of a point as `unflatten3` of three `Pi.single` updates of the flat function, and `map_sum` and `map_sub` move `unflatten3` out of the sums, since it is additive.
- **Result views.** `plato_view NAME := PREV as V` applies when `PREV`'s body is `V e` under its binders: `NAME` is `fun xs => e`, equal to `PREV` up to `V` by `rfl`, and `V` joins the stage's view. It comes after both restrictions, which need an identity view, and before `sum_to_loop`.
- **Updates as loops.** `sum_to_loop` and `accumulator_thread` work in any additive commutative monoid, so the flat sum becomes two nested loops with the flat function as state. Each pair updates the output in the inner loop: `add_single` turns `acc + Pi.single k x` into `Function.update acc k (acc k + x)`, and `sub_single` likewise for `-`, so `out[i]` is increased and `out[j]` decreased by the pair's force, component by component. `let_intro` shares the force between the two updates. The order of the float operations is fixed here, over the reals, before `round64`.
- **Float fold of flat states.** The fold views a loop state of type `ℕ → ℝ` as `fun k => (out.get k).toReal` for an `out : F64Array n`. `Function.update` of the view at `k < n` with `y.toReal` folds to `out.set k y`; the fold puts the bounds of the enclosing loops in scope and discharges `k < n` by `omega`. The zero function is the view of `PackedArray.zero`, whose bytes are `+0.0`. The result type changes to `F64Array n` and the view reads it as reals.
- **Fixed slots in registers.** In the inner loop, `out[3i+c]` is updated at an index that does not depend on the loop. LLVM cannot keep it in a register, because it cannot prove `out[3j+c']` never aliases it. `promote_slots` moves such slots into the loop state: the state becomes the tuple of the slots' values and the array, and the slots are written back after the loop, by `Loop.range_map` with the map that writes the slots into the array. The float operations and their order do not change. The side conditions, that the slots are distinct from each other and from the loop's other writes, are proven by `omega` from the loop bounds.
- **To Base.** `fn_to_mem` turns `out.get` and `out.set` into `ByteArray.read` and `ByteArray.write`, and changes each loop state and `let` whose type holds a `PackedArray` to its memory form, with each array replaced by its `ByteArray`, by `Loop.range_map`, so the Base term carries no proof; the result is read back with `PackedArray.ofBuf` (`ofBuf_val`). `nat_to_u64` gives `load` and `store`. The lowering allocates nothing: the initial `PackedArray.zero` becomes a wrapper `let`, the LLVM function returns `void`, and the wrapper reads the result from the final memory. A loop whose state holds the buffer keeps it in memory and its scalar components in `phi`s: the memory at the loop header is the initial memory with that buffer replaced by the state's buffer, and the loop invariant is that the buffer keeps its size.

### Time stepping

The trajectory `newton_forward U pos vel t` is spec-only: `Classical.epsilon` of the predicate `NewtonForward`, which says that positions `x` and velocities `u` start at `pos` and `vel`, and that for `t ≥ 0`, `HasDerivAt x (u t) t` and `HasDerivAt u (-(∇U (x t)) - u t) t`. There is no smoothness conjunct, so the discretized predicate has a solution that can be constructed. The pipeline for `newton_forward (lj_U σ ε) pos vel (n * dt)`:

- **Restrictions first.** `plato_restrict` needs an identity view, so both restrictions come first: `σ ε : F64Array (N * N)`, `pos vel : F64Array (3 * N)`, `dt : F64` with the precondition `0 < dt.toReal`, `n : ℕ` with time `n * dt.toReal`, and the size bound in the form `lj_F` uses.
- **Derivatives as limits.** `hasDerivAt_iff_tendsto_slope_zero` rewrites each `HasDerivAt` inside the predicate as `HasLim0 (fun h => h⁻¹ • (f (t + h) - f t)) L`, where `HasLim0 E L` is `Tendsto E (𝓝[≠] 0) (𝓝 L)`. Exact.
- **`Limit dt`, twice.** The rule's values are the operator, not the proposition, because any two propositions are related by some `Tendsto` statement and its value at `h`:

  ```lean
  def Limit : Rule where
    name := "Limit"
    α := (n : ℕ) → (ℝ → ℝ^n) → ℝ^n → Prop
    rel A B := A = @HasLim0 ∧ ∃ h > 0, B = (fun _ E L => E h = L) ∨ B = (fun _ E L => E (-h) = L)
  ```

  The place's scope is `{h : ℝ // 0 < h}`, holding `dt.toReal` with the proof of `0 < dt.toReal`. The velocity's quotient is evaluated at `dt` (forward) and the position's at `-dt` (backward): symplectic Euler, one force evaluation per step.
- **Grid solution.** One lemma, stated on the predicate as `Limit dt` leaves it, with the step `G` given in the directive: every solution has `(x (n * dt), u (n * dt)) = step^[n] (pos, vel)`, with `step (x, u) = let u' := u + dt • (G x - u); (x + dt • u', u')`, and one exists (the grid values on each cell `[k dt, (k + 1) dt)`, and `pos - dt • vel` before 0). So `Classical.epsilon` of the predicate, read at `n * dt`, is the iterated step. Exact, given `0 < dt`.
- **Iteration as a loop.** `step^[n] s = Loop.range 0 n s (fun _ => step)`.
- **Distinctness guard.** The forces equal the compiled ones only at distinct positions, and that holds or fails along the trajectory, not on the inputs. `iterate_guard` turns `f^[n] s` into a loop carrying a flag, `(ok, s)`, that applies `f` while a decidable `P s` holds and stops otherwise, and returns `f^[n] s` when the flag stays true. `plato_view` removes the fallback, so the compiled function returns the flag with the state; `ok = false` claims nothing. `P` is chosen to be cheap: every pair's squared distance, rounded in the order `lj_F` computes it, is nonzero. That implies distinct positions (`hd`), because equal coordinates give a zero difference, and it can be false for distinct positions only when the squared distance underflows, which only stops the loop early.
- **Elementwise update.** The vector update of the state becomes, by `Loop.range_map`, a loop over components of flat `ℕ → ℝ` states with `Function.update`, as in [array results](#array-results).
- **Floats and forces from rung 3.** The step computes the force once, as a let, `f := flatten_pos (lj_F σ ε (points of x))`, then updates the components with `v := u k + dt * (f k - u k)`. `Round64` rounds the update's operations but not the force. The fold makes the states `F64Array`s, keeps the force let as a real vector, and folds `rnd (f k - u.toReal)` with a last-resort rule, `rnd r = (ofReal r).toReal`, which holds by definition. `use_compiled` (`plato_use`) replaces it by `lj_F.s16`, the float stage of `lj_F`'s chain, using `lj_F.s16.cert` inside the step's context through `Cert.map`; `hd` is proven from the guard. The trajectory's own memory and integer stages then run over the whole program, `lj_F`'s loops included. `lj_F`'s approximation uses join the trajectory's certificate at that place. Now `f k` is a float, and the fused lemma `u + d * ofReal (a.toReal - u.toReal) = u + d * (a - u)` removes the `ofReal`, so the update is the same float operations as the Rust baseline. `ofReal ∘ toReal` is not the identity, since it maps -0 to +0; the fused lemma holds anyway, because a -0 difference only matters when it is added to a -0. The translator rejects a leftover `ofReal`.
- **One pass over the pairs.** After `lj_F.s16` is inlined, the force does not depend on the guard's proof, so its `let` moves before the `if`: it is computed for every step and discarded when the guard fails, which is safe because it only writes the force buffer. The guard, `decide (∀ i < j, r²ᵢⱼ ≠ 0)`, becomes a loop over the same pairs with a Boolean `and`. The two loop nests have the same bounds and read only the positions, so `loop_fuse` pairs them into one nest, and `cse_lets` replaces the guard's `r²` by the force's `let`. The check costs one comparison and one `and` per pair. The comparison is `Flt.une r2 0`, IEEE's unordered-or-not-equal, which agrees with `r2.toReal ≠ 0` for the finite result of a float operation.
- **Memory.** The time loop's state is the buffers of `x` and `u`, written in place under the linearity rule. The force buffer, which `lj_F`'s loops start from `zeros`, is created and dead within one step; `reuse_buffer` makes it part of the loop state, allocated once by the wrapper and cleared each step by a loop of zero stores (`fill b 0 = zeros n`, with `size b = n` as a loop invariant). `plato_flag` makes the step branch-free, `(ok && P s, step s)`, exact under the view: steps after a failure compute on values the view does not read, so no conditional reaches LLVM. Before lowering, `float_lets` and `bind_loops` give each nested loop its own `let`. The LLVM function allocates nothing, writes `x`, `u` and the force scratch, and returns the flag as an `i1`.

### Trajectory harness

Rung 4b writes the trajectory's frames to a DCD file, compiled by Plato down to POSIX calls.

- **Source.** `frames k = newton_forward (lj_U σ ε) pos vel (((k * m : ℕ)) * dt)` for `k = 0 … F`, and `harness path = writeBinFile path (dcd dt m frames)`, a `World → World`.
- **DCD.** Little-endian CHARMM DCD. A header record: markers `84 … 84` around "CORD" and 20 `i32` slots, NSET `= F + 1`, ISTART `= 0`, NSAVC `= m`, NSTEP `= F * m`, zeros, NAMNF `= 0`, DELTA as `f32`, no unit cell, version 24. A title record with one fixed 80-byte line. An atom count record `4, N, 4`. Then per frame three records, the x, y and z coordinates as `N` `f32`s each, framed by `4N`. A coordinate is the position rounded once to binary32: exact by definition. Preconditions: `F + 1`, `m` and `4N` below `2^31`; positions finite and in binary32 range. PDB output (decimal formatting) is a later step; a hand-written PDB serves as the topology for now.
- **Frames as a loop.** `step^[k * m] = (step^[m])^[k]`, so the frames are the states of a loop over `k` whose body is the 4a time loop for `m` steps (`iterate_frames`). One guard flag runs across all frames.
- **Guard view.** The harness returns the flag and the world; the view is `∃ bytes, w' = w.setFile path bytes ∧ (ok → bytes = dcd …)`. So the program touches only `path`, and its contents are claimed only when the flag is true. The compiled code stays branch-free and writes every frame.
- **Streaming.** `dcd` is a loop of concatenations, `Loop.range 0 (F + 1) hdr (fun k acc => acc ++ frame k)`. One lemma, `stream_writes`, turns `writeBinFile p` of such a loop into `open`, a write of `hdr`, a loop of frame writes, and `close`. A frame is built in one reused buffer of `3 (4N + 8)` bytes.
- **The world in LLVM.** `State` and `Result` gain a `world : World` field, holding file contents and a small table of descriptors, kept reducible on symbolic values. Every instruction except an external call passes it through. `exec_loop` gains `ww : S → World` beside `mm`. A `write` lowers to `call i64 @write(…)` followed by a check that branches to `unreachable` unless the result is the length. `open` and `close` are checked likewise. In the model these calls always succeed, so the checks are dead in the proofs and justified by the trust claim alone.
- **The binding.** `plato_native` for an IO stage gives an `IO Bool`. It cannot be equal to the `World → Bool × World` stage by `rfl`, so "this action implements the stage" is a new trusted binding. An abort inside the JIT ends the Lean process.
- **Trusted additions**, all needing approval: the `World` model and the externals `open` (variadic, with Linux's `O_WRONLY | O_CREAT | O_TRUNC`), `write` and `close`; the path passed as a NUL-terminated buffer (a path with an interior NUL is rejected by the wrapper); the IO binding; and the instructions `fptrunc`, `trunc` to `i32`, `store float`, `store i32`, `icmp eq`/`slt`, `call` and `unreachable` (an extension of "the LLVM semantics matches real LLVM").
- **Benchmark.** A Rust baseline writes the same bytes, compared byte for byte; at n = 500, m = 10, F = 10 the force dominates.

## Open questions

- **Reliance on LLVM's optimizer.** Proposed: run LLVM's standard optimizations on the emitted code, with strict float semantics (no fast-math), and trust it as we trust clang. Plato's transformations do what LLVM cannot: algorithms, real-number algebra, data representation. The Rust baseline uses the same optimizer.
- **Exceptional float values.** The model covers finite values, with correct rounding and signed zeros. It does not describe infinities or NaN, and Lean's convention `x / 0 = 0` differs from hardware. The proposed trust precondition is in [the float model](#the-float-model): finite inputs, no division by zero, finite results. How this precondition is checked or stated in the final theorem is open.

## What is trusted

For a compiled function, the trust report lists:

| Item | When |
|---|---|
| The Lean kernel | always |
| Approved approximation rules, with counts and places | when used |
| Preconditions on inputs | when present |
| `sorry`s and extra axioms | when present; the goal is none |
| The LLVM semantics matches real LLVM for the instructions used, including the byte layout of the primitive `Storable` instances | always |
| The printer from the LLVM data type to text, clang, LLVM's optimizer | always |
| Hardware floats match the float model | float code |
| The `implemented_by` binding, the JIT runtime (clang invocation, loading, the copy of shared buffers, the call) and the entry point | always |
| The OS behaves like the `World` model; nothing else touches the files | IO programs |
