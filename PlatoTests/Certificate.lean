import Plato.Certificate

/-! Tests for certificates: a two-step chain from a real sum of floats to a float sum. -/

open Plato

/-- Rounding the sum `a + b` of two floats read as reals. -/
noncomputable def roundSum : ApproxStep Round64 (fun (a b : F64) => a.toReal + b.toReal)
    (fun a b => Flt.rnd 11 52 (a.toReal + b.toReal)) where
  γ := F64 × F64
  ctx L := fun a b => L (a, b)
  lhs p := p.1.toReal + p.2.toReal
  rhs p := Flt.rnd 11 52 (p.1.toReal + p.2.toReal)
  ok _ := rfl
  h_pre := rfl
  h_post := rfl

/-- The real sum, approximated by the float sum: one `Round64` step, then an exact fold. -/
noncomputable def sumCert : Cert (fun (a b : F64) => a.toReal + b.toReal) (fun a b => (a + b).toReal) :=
  .trans (.approx Round64 "a + b" roundSum)
    (.exact (funext fun a => funext fun b => (Flt.toReal_add a b).symm))

example : sumCert.uses = [("Round64", "a + b")] := rfl
example : sumCert.UsesOnly ["Round64"] := by decide
example : ¬ sumCert.UsesOnly ["Round32"] := by decide
