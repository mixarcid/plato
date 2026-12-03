import Lake
open Lake DSL System

/-! The Lake package: the library, the JIT runtime, tests, examples and benchmark drivers. -/

package plato

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

@[default_target] lean_lib Plato

@[default_target] lean_lib PlatoTests

@[default_target] lean_lib Examples where
  srcDir := "examples"
  roots := #[`lj, `lj_pair_U, `lj_U, `lj_F, `newton_forward]

/-- The C half of the JIT runtime. -/
target platoRuntime.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "PlatoRuntime" / "runtime.c")
  buildO (pkg.buildDir / "runtime" / "runtime.o") src
    #["-I", (← getLeanIncludeDir).toString, "-fPIC"]

/-- The runtime's C functions, linked into executables and loaded by the editor. -/
extern_lib platoRuntimeC pkg := do
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "platoRuntimeC") #[← platoRuntime.o.fetch]

/-- The JIT runtime. Precompiled, so the editor's interpreter can call its C functions; it imports
only Lean core, so precompiling it does not involve Mathlib. -/
lean_lib PlatoRuntime where
  precompileModules := true

/-- Benchmark driver for `lj_pair_U`, run by `scripts/bench.sh`. -/
@[default_target] lean_exe plato_lj_pair_u where
  srcDir := "examples/bench"
  root := `LjPairU

/-- Benchmark driver for `lj_U`, run by `scripts/bench.sh`. -/
@[default_target] lean_exe plato_lj_u where
  srcDir := "examples/bench"
  root := `LjU

/-- Benchmark driver for `lj_F`, run by `scripts/bench.sh`. -/
@[default_target] lean_exe plato_lj_f where
  srcDir := "examples/bench"
  root := `LjF

/-- Benchmark driver for the trajectory, `newton_forward`, run by `scripts/bench.sh`. -/
@[default_target] lean_exe plato_trajectory where
  srcDir := "examples/bench"
  root := `Trajectory
