import «lj_pair_U»

/-! Tests for the `lj_pair_U` compilation: the certificate uses `Round64` exactly 16 times and no other rule. -/

open Plato

example : lj_pair_U.s8.cert.uses.length = 16 := by decide
example : lj_pair_U.s8.cert.UsesOnly ["Round64"] := by decide
