import Lake
open Lake DSL System

/-! The Lake package: the library, tests, examples, and the native code of compiled examples. -/

package plato

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.35.0"

@[default_target] lean_lib Plato

@[default_target] lean_lib PlatoTests

@[default_target] lean_lib Examples where
  srcDir := "examples"
  roots := #[`lj, `lj_pair_U]

/-- Flags for the system clang: no fast-math and no floating-point contraction, so the native code
computes the float model's operations. SLP vectorization is off because, on scalar code, it adds
shuffles that the Rust baselines' LLVM does not. -/
def clangFlags : Array String :=
  #["-c", "-O3", "-ffp-contract=off", "-fno-slp-vectorize", "-fPIC", "-Wno-override-module"]

/-- The LLVM files printed by `#plato_emit`, compiled with `clangFlags` into one static library. -/
extern_lib platoNative pkg := do
  let dir := pkg.dir / "examples" / "llvm"
  let lls := (← dir.readDir).filter (·.path.extension == some "ll")
  let objs ← lls.mapM fun ent => do
    let src ← inputTextFile ent.path
    let obj := pkg.buildDir / "llvm" / (ent.path.withExtension "o").fileName.get!
    buildFileAfterDep obj src (extraDepTrace := return .ofHash (pureHash clangFlags)) fun srcFile => do
      IO.FS.createDirAll (pkg.buildDir / "llvm")
      proc {
        cmd := "clang"
        args := clangFlags ++ #[srcFile.toString, "-o", obj.toString] }
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "platoNative") objs

/-- Benchmark driver for `lj_pair_U`, run by `scripts/bench.sh`. -/
@[default_target] lean_exe plato_lj_pair_u where
  srcDir := "examples/bench"
  root := `LjPairU
