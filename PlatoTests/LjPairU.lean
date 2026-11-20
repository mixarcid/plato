import «lj_pair_U»
import Plato.Report

/-! Tests for the `lj_pair_U` compilation: the certificate of the compiled stage uses `Round64`
exactly 16 times and no other rule, and the compiled stage's type is that of the float stage. -/

open Plato

example : lj_pair_U_compiled.cert.uses.length = 16 := by decide
example : lj_pair_U_compiled.cert.UsesOnly ["Round64"] := by decide

/--
info: Approximations:
  Round64, 16 use(s):
    Flt.toReal x1 - Flt.toReal x2
    Flt.toReal y1 - Flt.toReal y2
    Flt.toReal z1 - Flt.toReal z2
    Flt.toReal σ * Flt.toReal σ
    t4 * t4
    t3 * t3
    Flt.rnd 11 52 (t4 * t4) + Flt.rnd 11 52 (t3 * t3)
    t2 * t2
    Flt.rnd 11 52 (Flt.rnd 11 52 (t4 * t4) + Flt.rnd 11 52 (t3 * t3)) + Flt.rnd 11 52 (t2 * t2)
    Flt.rnd 11 52 (Flt.toReal σ * Flt.toReal σ) / Flt.rnd 11 52 (Flt.rnd 11 52 (Flt.rnd 11 52 (t4 * t4) + Flt.rnd 11 52 (t3 * t3)) + Flt.rnd 11 52 (t2 * t2))
    t1 * t1
    Flt.rnd 11 52 (t1 * t1) * t1
    4 * Flt.toReal ε
    t0 * t0
    Flt.rnd 11 52 (t0 * t0) - t0
    Flt.rnd 11 52 (4 * Flt.toReal ε) * Flt.rnd 11 52 (Flt.rnd 11 52 (t0 * t0) - t0)
Preconditions: none.
Axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#plato_report lj_pair_U_compiled

example : lj_pair_U.s9.llvm.blocks.length = 1 := rfl

/-- `lj_pair_U` in Lean's `Float`, in the operation order of the compiled code. -/
def ljPairRef (σ ε x1 y1 z1 x2 y2 z2 : Float) : Float :=
  let t4 := z1 - z2
  let t3 := x1 - x2
  let t2 := y1 - y2
  let t1 := σ * σ / (t3 * t3 + t2 * t2 + t4 * t4)
  let t0 := t1 * t1 * t1
  4 * ε * (t0 * t0 - t0)

/-- The JIT-compiled function agrees bit for bit with the reference, on negative and positive results. -/
def ljPairAgrees (xs : List Float) : Bool :=
  match xs with
  | [σ, ε, x1, y1, z1, x2, y2, z2] =>
    F64.toUInt64 (lj_pair_U_compiled (.ofFloat σ) (.ofFloat ε) (.ofFloat x1) (.ofFloat y1)
      (.ofFloat z1) (.ofFloat x2) (.ofFloat y2) (.ofFloat z2)) == (ljPairRef σ ε x1 y1 z1 x2 y2 z2).toBits
  | _ => false

#guard ljPairAgrees [1, 1, 0, 0, 0, 1.1, 0.2, -0.3]
#guard ljPairAgrees [1.05, 0.7, 2.5, -1.25, 3, 3.1, -0.5, 2.4]
#guard ljPairAgrees [0.95, 1.3, 0, 0, 0, 0.9, 0, 0]
