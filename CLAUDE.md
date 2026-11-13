# Plato

Plato turns a simple Lean function, or only its specification, into fast native code through a library of small, proven transformations. Every step down to LLVM is checked by the Lean kernel, apart from explicitly approved approximations.

**The design principle: simple code, plus transformations that make it fast.**
- The program stays an ordinary Lean term at every stage. A transformation returns a new term and a proof that it equals the old one.
- Transformations are small, simple and general. A transformation is never a statement about one example function; the example only decides which transformations get written first.
- Approximations are the only unproven steps. Each is a named rule, as narrow as possible, with everything around it proven.
- Plato is not a universal compiler. The library grows one ladder rung at a time, driven by the molecular dynamics example.
- When a design changes, delete the old code. Never keep two designs side by side.

## Documents

| File | What it holds | Who edits it |
|---|---|---|
| [docs/SPEC.md](docs/SPEC.md) | What Plato is and must do; the design decisions and proposals | Decisions: **the user only**. Proposals: may be revised during a run when a rung requires it, recorded under "Needs review" |
| [docs/PLAN.md](docs/PLAN.md) | The ladder rungs as checklists, reflecting the current state | Kept up to date every run |
| [docs/TRANSFORMATIONS.md](docs/TRANSFORMATIONS.md) | The catalogue of transformations and approximations, each marked as planned or proven | Updated with every transformation added or changed |
| `docs/TRACE_<function>.md` | One worked compilation per ladder target, stage by stage | Must match the real stages once the function compiles |
| Docstrings | API docs for every declaration | Written *after* the declaration is finished |
| [README.md](README.md) | Short overview, build instructions, benchmark table | Benchmark table after every run |
| `logs/<date>-<day\|night>/` | Run logs: `progress.md`, `review.md` | Written during each run |

## Layout

| Path | Contents |
|---|---|
| `Plato/` | the library: transformations, the float model, Base and its loop functions, the LLVM data type and semantics, the translator, the certificate and trust report |
| `PlatoTests/` | tests: modules that must elaborate |
| `examples/` | the molecular dynamics code (`lj.lean` moves here), one compilation per ladder target, Rust baselines (`rust/`), benchmark sizes |
| `bench/results/` | one JSON file of benchmark results per run |
| `scripts/` | `bench.sh` and other tooling |
| `docs/`, `logs/` | documents; run logs |

## Working with the user

- The user is a solo developer, new to Lean metaprogramming, with light compiler background. Explain tactics, `MetaM` and elaboration concepts when they come up; don't assume them.
- Ask design questions one at a time, each with a recommended answer.

## Writing rules

These apply to everything outside `logs/`: docs, docstrings, comments, names.
- **Describe only the current state of the repo.** No `V2`, `New`, `Old` in names. No "previously", "we used to", "an earlier draft", and no rejected designs. History lives in git and `logs/`.
- **No section or paragraph numbers**, in code or docs. Link the document or a heading inside it.
- **Be concise.** Say what a thing does, plus a one-line rationale for anything that could be confusing.
- **Docs are rewritten, not appended to.** When the design changes, edit the affected section so it reads as if it was always that way.
- **Docstrings:** every declaration in `Plato/` gets a `/-- … -/` docstring, one to three sentences. Every Lean file starts with a `/-! … -/` module docstring saying what it contains.
- **A transformation's docstring** states what it rewrites to what, its side conditions, and whether it is exact or an approximation.

## Workflow

**Rungs.** Work goes rung by rung up the ladder in [docs/SPEC.md](docs/SPEC.md). A rung is compiled end to end, down to LLVM and running natively, before the next one starts. A rung is finished only when its compiled code runs within 10% of the Rust baseline.

**For each transformation or feature:**
1. If it changes the design, update the affected proposal in `docs/SPEC.md` first. Get a nontrivial design reviewed by a subagent before building it.
2. Write the lemma or procedure and a test that applies it.
3. Write the docstrings and update `docs/TRANSFORMATIONS.md`.
4. `lake build` passes; check `PLAN.md` boxes; add a line to the run's `progress.md`; commit.

**When the design does not survive a rung,** change it. Prefer changing the design over working around it, record the change under "Needs review", and delete what it replaces.

**Stages must be inspectable.** Every compilation can print the function after each step. Use this to debug, and to keep the trace documents honest.

Commit small, on `main`, with `lake build` green at every commit.

## Runs

The user checks in most mornings and evenings. Work in between is autonomous. A run started between 06:00 and 18:00 local is a `day` run, otherwise a `night` run.

**Start of a run:** create `logs/<YYYY-MM-DD>-<day|night>/progress.md`. Read the previous run's `review.md`, any answers the user left there, and `docs/PLAN.md`.

**During the run,** append to `progress.md` as you go: each feature finished and each decision made, one or two lines each, with the commit hash.

**Decisions:** when a choice is the user's to make, pick the recommended option, record it under "Needs review" in `review.md`, and carry on. Stop and wait only for something hard to reverse, a change to a decision in `SPEC.md`, a new approximation rule, or an addition to the trusted base.

**End of a run:**
1. Run the benchmark suite (`scripts/bench.sh`) and update the table in `README.md`.
2. Write `review.md`, short enough to read in two minutes:
   - **Done:** what changed, in a few bullets.
   - **Needs review:** the decisions the user should check, most important first, each linking to its `progress.md` entry.
   - **Benchmarks:** what moved.
   - **Next:** the plan for the following run.

## Examples and benchmarks

Every ladder target has:
- the Lean source, written as simply as possible, with spec-only functions where they make it simpler;
- its compilation: the sequence of directives that takes it to LLVM;
- a hand-optimized Rust baseline computing the same thing, single-threaded on CPU for now.

`scripts/bench.sh` runs the whole suite at the end of every run, in under 30 minutes. For each function it records whether it compiles, the approximations used, Plato's and Rust's run times, and their ratio, and checks Plato's result against Rust's. Where both perform the same float operations in the same order, the results must agree bit for bit.

The README table shows every ladder target, including the ones that do not compile yet.

## Correctness rules

- No `sorry`, no `native_decide`, no new axioms. The only axioms are `propext`, `Classical.choice`, `Quot.sound`.
- An approximation is never an axiom and never a `sorry`. It is a recorded use of an approved rule in the certificate. Adding a new approximation rule needs the user's approval.
- Do algebra over the reals, where it is exact. Convert to floats as late as possible.
- The trusted base is the list in [docs/SPEC.md](docs/SPEC.md#what-is-trusted). Anything that adds to it needs the user's approval.
- "Compiles" means: a complete certificate from the source function to the LLVM program, and the native code runs. A function whose chain has a gap does not compile.

## Building

```
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:$PATH
lake exe cache get      # prebuilt Mathlib; never build Mathlib from source
lake build              # library, tests and examples
scripts/bench.sh        # benchmark suite, updates the README table
```
